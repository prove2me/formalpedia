-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.exists_smooth_moore_dirichlet_solution
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:18:24.904868+00:00
-- url     : https://prove2.me/submissions/f5fbe592-ad30-4232-a50e-451b3982aed5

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
import Definitions.hex_aa.hex_e1.Def_OAIQ538LSB011

section
-- module Solutions.OAIQ538LS.Moore_Rank_One
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affineness of the signed quaternionic determinant polynomial. -/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- A product is affine in a perturbation supported at at most one factor. -/
theorem prod_affine_of_sparse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring

theorem pairedPerturbation_support (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : pairedPerturbation n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [pairedPerturbation, hh.1, hh.2] at h

theorem pairedPerturbation_sparse (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    pairedPerturbation n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      pairedPerturbation n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := pairedPerturbation_support n k _ _ hh.1
  have hj := pairedPerturbation_support n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)

/-- Affine dependence of the Pfaffian on one distinguished skew pair. -/
theorem pfaffian_add_paired (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    pfaffian n (M + t • pairedPerturbation n k) =
      pfaffian n M + t * (pfaffian n (M + pairedPerturbation n k) - pfaffian n M) := by
  unfold pfaffian
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prod_affine_of_sparse _ _ (pairedPerturbation_sparse n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem skewComplexify_coordinateProjector (n : ℕ) (k : Fin n) :
    skewComplexify (coordinateProjector n k) = pairedPerturbation n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [coordinateProjector, pairedPerturbation, skewComplexify, skewQuaternion,
      quaternionMatrix, symplecticUnit, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl

/-- The signed Moore determinant is affine in each real diagonal coordinate. -/
theorem mooreDet_add_coordinate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    mooreDet n (A + t • coordinateProjector n k) =
      mooreDet n A + t * (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
  unfold mooreDet
  rw [skewComplexify_add, skewComplexify_real_smul, skewComplexify_coordinateProjector,
    pfaffian_add_paired]
  rw [skewComplexify_add, skewComplexify_coordinateProjector]
  simp

end OAI.LinearAlgebra.Moore
end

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

/-- An actual quaternionic inverse remains positive definite in the faithful
complex representation. -/
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Algebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebraic quaternionic Hessian and current identities from
`sections/calculus.tex` and `sections/current.tex`.

`hessianMap` acts on an ordinary real Hessian, exactly as in equation
(quaternionic-hessian), and permits either three or four real slots.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

noncomputable section

private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

theorem gradientMap_fourSlots {m : Type*} (ξ : m × Fin 4 → ℝ) (a : m) :
    gradientMap fourSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), ξ (a, 3)⟩ := by
  ext <;> simp [gradientMap, fourSlots, Fin.sum_univ_four]

theorem gradientMap_fourSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) fourSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_fourSlots, gradientMap_fourSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
  · exact congrArg (fun q : Q => q.imK) ha

theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]

theorem realCoefficients_isSymm {m s : Type*} (e : s → Q) (A : Matrix m m Q)
    (hA : A.IsHermitian) : (realCoefficients e A).IsSymm := by
  apply Matrix.ext
  intro a b
  change (star (e b.2) * A b.1 a.1 * e a.2).re =
    (star (e a.2) * A a.1 b.1 * e b.2).re
  rw [← Quaternion.re_star (star (e a.2) * A a.1 b.1 * e b.2)]
  simp only [star_mul, star_star, hA.apply b.1 a.1, mul_assoc]

/-- Quaternionic conservation implies conservation of every real coefficient column.
The derivative array `dA` can be the derivatives of any matrix field at a point. -/
theorem realCoefficients_divergence_zero {m s : Type*} [Fintype m] [Fintype s]
    (e : s → Q) (dA : m × s → Matrix m m Q)
    (h : ∀ b, strongDivergence e dA b = 0) (b : m × s) :
    ∑ a : m × s, realCoefficients e (dA a) a b = 0 := by
  simp only [realCoefficients, Fintype.sum_prod_type]
  simp only [← re_sum, ← Finset.sum_mul]
  change (strongDivergence e dA b.1 * e b.2).re = 0
  rw [h, zero_mul]
  rfl

end
end OAI.Analysis.Calculus.Quaternion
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

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Symbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict positivity of the real rank-one symbol of the quaternionic linearization. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem quaternion_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

theorem quaternionRealTrace_outer {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ) :
    (∑ i, ((C * OAI.Analysis.Calculus.Quaternion.outer g) i i).re) = (quaternionForm C g).re := by
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternionForm, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * g j) (star (g i))

theorem mooreDifferential_outer_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) (hg : g ≠ 0) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer g) := by
  have hC := OAI.LinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have hq := (OAI.LinearAlgebra.Moore.complexify_posDef_iff (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC g hg
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_inverse n A (OAI.Analysis.Calculus.Quaternion.outer g) C (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (OAI.Analysis.Calculus.Quaternion.outer_isHermitian g) hAC hCA, quaternionRealTrace_outer]
  exact mul_pos hdet hq

end OAI.Analysis.PDE.Dirichlet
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
-- module Solutions.OAIQ538LS.Moore_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine quaternionic Hermitian cofactor matrix representing the first
variation, and its positivity on the closed positive cone. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

theorem quaternionDualVector_apply (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (quaternionDualVector L) * q).re = L q := by
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • ⟨0, 1, 0, 0⟩ +
      q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
    ext <;> simp
  have hL : L q = q.re * L 1 + q.imI * L ⟨0, 1, 0, 0⟩ +
      q.imJ * L ⟨0, 0, 1, 0⟩ + q.imK * L ⟨0, 0, 0, 1⟩ := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL]
  simp [quaternionDualVector]
  ring

theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem realTrace_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A * B) = realTrace (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [quaternion_re_sum] using quaternionRealTrace_mul_comm n A B

theorem realTrace_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace Aᴴ = realTrace A := by
  simp [realTrace, Matrix.trace_conjTranspose]

theorem realTrace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A + B) = realTrace A + realTrace B := by simp [realTrace]

theorem realTrace_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (c • A) = c * realTrace A := by simp [realTrace]

theorem rawCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (rawCofactor n A * D) = mooreDifferential n A D := by
  change (∑ i, (rawCofactor n A * D) i i).re = mooreDifferentialLinear n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, quaternion_re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact quaternionDualVector_apply ((mooreDifferentialLinear n A).comp (quaternionEntryLinear i j))
    (D i j)

theorem mooreCofactor_isHermitian (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : (mooreCofactor n A).IsHermitian := by
  rw [Matrix.IsHermitian, mooreCofactor, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

theorem realTrace_star_left {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (Cᴴ * D) = realTrace (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    realTrace (Cᴴ * D) = realTrace (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = realTrace (D * C) := realTrace_conjTranspose _
    _ = realTrace (C * D) := realTrace_mul_comm _ _

theorem mooreCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (mooreCofactor n A * D) = mooreDifferential n A D := by
  rw [mooreCofactor, Matrix.smul_mul, Matrix.add_mul, realTrace_smul, realTrace_add,
    realTrace_star_left _ _ hD, rawCofactor_pairing]
  ring

theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

theorem realTrace_mul_outer {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) : realTrace (C * OAI.Analysis.Calculus.Quaternion.outer z) = (OAI.Analysis.PDE.Dirichlet.quaternionForm C z).re := by
  change (∑ i, (C * OAI.Analysis.Calculus.Quaternion.outer z) i i).re = (∑ i, ∑ j, star (z i) * C i j * z j).re
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * z j) (star (z i))

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the signed determinant, its differential, and its cofactor,
including at singular matrices. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)

theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))

theorem quaternionDualVector_eq (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    quaternionDualVector L = L 1 • (1 : Quaternion ℝ) +
      L qeI • qeI +
      L qeJ • qeJ +
      L qeK • qeK := by
  ext <;> simp [quaternionDualVector, qeI, qeJ, qeK] <;> rfl

theorem contDiff_rawCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (rawCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [rawCofactor, quaternionDualVector_eq]
  apply quaternionStarCLM.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    mooreDifferential n A (single j i 1) • (1 : Quaternion ℝ) +
      mooreDifferential n A (single j i qeI) • qeI +
      mooreDifferential n A (single j i qeJ) • qeJ +
      mooreDifferential n A (single j i qeK) • qeK)
  exact (((contDiff_mooreDifferential_left n k _).smul contDiff_const).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const) |>.add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)

theorem contDiff_mooreCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (rawCofactor n A i j + star (rawCofactor n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) i)) j
  have h₂ := quaternionStarCLM.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)

end OAI.LinearAlgebra.Moore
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

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Coercivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- A compact family of strictly positive continuous quadratic symbols has a
uniform positive ellipticity constant. -/
theorem uniform_positive_quadratic_lower
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ q x v := by
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod hsphere) hq
  have hpnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hpne : p.2 ≠ 0 := by intro h; simp [h] at hpnorm
  refine ⟨q p.1 p.2, hpos p.1 hp.1 p.2 hpne, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.ge
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q p.1 p.2 ≤ q x u :=
      hmin (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)
    calc
      q p.1 p.2 * ‖v‖ ^ 2 ≤ q x u * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q x (‖v‖ • u) := (mul_comm _ _).trans (hscale x hx ‖v‖ u).symm
      _ = q x v := by rw [hvu]

theorem fourSlot_unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : CoordinateSpace n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨coordinateVector i, ?_⟩
  simp [coordinateVector]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Moore_Adjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cofactor adjugate identity, including singular quaternionic matrices. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix

theorem realTrace_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A - B) = realTrace A - realTrace B := by simp [realTrace]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Outer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affine dependence in arbitrary quaternionic directions. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion

theorem exists_right_inverse_of_mulVec_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h

theorem columnExtension_mulVec {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [columnExtension, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]

theorem columnExtension_mulVec_injective {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (columnExtension v k).mulVec := by
  change Function.Injective (quaternionMulVecLinear (columnExtension v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : columnExtension v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [columnExtension_mulVec] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [columnExtension_mulVec] at hi
  simpa only [hxk, mul_zero, add_zero] using hi

theorem columnExtension_column {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ Pi.single k 1 = v := by
  rw [columnExtension_mulVec]
  funext i
  simp

theorem outer_congruence {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * OAI.Analysis.Calculus.Quaternion.outer v * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem coordinateProjector_eq_outer {n : ℕ} (k : Fin n) :
    coordinateProjector n k = OAI.Analysis.Calculus.Quaternion.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [coordinateProjector, OAI.Analysis.Calculus.Quaternion.outer, hi, hj]

theorem columnExtension_projector {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k * coordinateProjector n k * (columnExtension v k)ᴴ = OAI.Analysis.Calculus.Quaternion.outer v := by
  rw [coordinateProjector_eq_outer, outer_congruence, columnExtension_column]

/-- Affineness in a completely arbitrary quaternionic rank-one direction. -/
theorem mooreDet_add_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A +
      t * (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : OAI.Analysis.Calculus.Quaternion.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [OAI.Analysis.Calculus.Quaternion.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := columnExtension v k
    obtain ⟨C, hBC⟩ := exists_right_inverse_of_mulVec_injective B
      (columnExtension_mulVec_injective v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * coordinateProjector n k * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer v := columnExtension_projector v k
    have hrep (s : ℝ) : B * (D + s • coordinateProjector n k) * Bᴴ = A + s • OAI.Analysis.Calculus.Quaternion.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v) = (complexify B).det.re *
        (mooreDet n D + s * (mooreDet n (D + coordinateProjector n k) - mooreDet n D)) := by
      rw [← hrep s, mooreDet_congruence, mooreDet_add_coordinate]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1

theorem mooreDifferential_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) 0 := by
    simp_rw [mooreDet_add_outer]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A)).const_add (mooreDet n A) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc

theorem mooreDet_add_outer_differential {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  rw [mooreDet_add_outer, mooreDifferential_outer]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_EllipticData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem logPrincipalSymbol_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) (hv : v ≠ 0) :
    0 < logPrincipalSymbol A v := by
  have hd := OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply div_pos _ hd
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hd
  intro hz
  have hzero : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (0 : Fin n × Fin 4 → ℝ) = 0 := by
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective (hz.trans hzero.symm)
  apply hv
  ext i
  exact congrFun heq i

end OAI.Analysis.PDE.Dirichlet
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

theorem operatorCoordinateMatrix_rankOne {n s : ℕ} (v : CoordinateSpace n s) :
    operatorCoordinateMatrix (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (coordinateVector i)) (coordinateVector j) = v i * v j
  simp [rankOne_apply, coordinateVector,
    EuclideanSpace.inner_single_right]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_RealOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

theorem detRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (detRealOperator A).toLinearMap.IsSymmetric := OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _

theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (OAI.LinearAlgebra.Moore.mooreDifferential n A
      (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const

theorem detRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) := by
  rw [detRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol]
  change OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
    (operatorCoordinateMatrix (rankOne ℝ v v))) = _
  rw [operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]

theorem detRealOperator_symbol_eq_log {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) = OAI.LinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v := by
  rw [detRealOperator_symbol, logPrincipalSymbol]
  exact (mul_div_cancel₀ _ (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne').symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Polarization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section

section Trilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Cubic polarization, without any symmetry assumption on the trilinear form. -/
theorem trilinear_six_term (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hB : ∀ x, B x x x = 0) (x y z : V) :
    B x y z + B x z y + B y x z + B y z x + B z x y + B z y x = 0 := by
  have hpoly :
      B x y z + B x z y + B y x z + B y z x + B z x y + B z y x =
      B (x + y + z) (x + y + z) (x + y + z) - B (x + y) (x + y) (x + y) -
        B (x + z) (x + z) (x + z) - B (y + z) (y + z) (y + z) +
        B x x x + B y y y + B z z z := by
    simp only [map_add, LinearMap.add_apply]
    abel
  simpa only [hB, sub_zero, add_zero] using hpoly

end Trilinear

section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

theorem cubicContraction_swap12 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T j i k) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C j i k) = cubicContraction T C := by
  unfold cubicContraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT j i k]

theorem cubicContraction_swap23 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T i k j) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C i k j) = cubicContraction T C := by
  unfold cubicContraction
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i k j]

/-- A cubic symbol vanishing on every diagonal annihilates every symmetric
third-order tensor. This is the algebraic passage from symbols to the
third derivatives in the cofactor-divergence identity. -/
theorem trilinear_symmetric_contraction_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x, B x x x = 0)
    (e : ι → V) (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k) (h23 : ∀ i j k, T i j k = T i k j) :
    cubicContraction T (fun i j k => B (e i) (e j) (e k)) = 0 := by
  let C := fun i j k => B (e i) (e j) (e k)
  have hz : cubicContraction T (fun i j k =>
      C i j k + C i k j + C j i k + C j k i + C k i j + C k j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [show C i j k + C i k j + C j i k + C j k i + C k i j + C k j i = 0 from
      trilinear_six_term B hB (e i) (e j) (e k), smul_zero]
  have hcycle : cubicContraction T (fun i j k => C j k i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C i k j) := cubicContraction_swap12 T h12 _
      _ = _ := cubicContraction_swap23 T h23 C
  have hcycle' : cubicContraction T (fun i j k => C k i j) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j i k) := cubicContraction_swap23 T h23 _
      _ = _ := cubicContraction_swap12 T h12 C
  have hreverse : cubicContraction T (fun i j k => C k j i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j k i) := cubicContraction_swap23 T h23 _
      _ = _ := hcycle
  simp only [cubicContraction, smul_add, Finset.sum_add_distrib] at hz
  change cubicContraction T C + cubicContraction T (fun i j k => C i k j) +
    cubicContraction T (fun i j k => C j i k) + cubicContraction T (fun i j k => C j k i) +
    cubicContraction T (fun i j k => C k i j) + cubicContraction T (fun i j k => C k j i) = 0 at hz
  rw [cubicContraction_swap23 T h23 C, cubicContraction_swap12 T h12 C,
    hcycle, hcycle', hreverse] at hz
  have h6 : (6 : ℝ) • cubicContraction T C = 0 := by
    calc
      _ = cubicContraction T C + cubicContraction T C + cubicContraction T C +
          cubicContraction T C + cubicContraction T C + cubicContraction T C := by module
      _ = 0 := hz
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℝ) ≠ 0)).mp h6

end Contraction
end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cubic symbol cancellation implies cancellation against symmetric third tensors. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

omit [DecidableEq ι] in
theorem coefficientTrilinear_apply (C : ι → ι → ι → W) (x y z : ι → ℝ) :
    coefficientTrilinear C x y z = ∑ i, ∑ j, ∑ k, (x i * y j * z k) • C i j k := by
  simp [coefficientTrilinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_smul, mul_assoc]

theorem coefficientTrilinear_single (C : ι → ι → ι → W) (i j k : ι) :
    coefficientTrilinear C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = C i j k := by
  simp [coefficientTrilinear_apply, Pi.single_apply]

theorem linearMap_matrix_expansion (L : Matrix ι ι ℝ →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    L A = ∑ i, ∑ j, A i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  congr 1
  ext i
  congr 1
  ext j
  rw [← map_smul]
  congr 1
  simp

theorem coefficientTrilinear_diagonal (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (x : ι → ℝ) :
    coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x =
      ∑ i, x i • L i (fun j k => x j * x k) := by
  rw [coefficientTrilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearMap_matrix_expansion (L i) (fun j k => x j * x k)]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]

/-- A cubic rank-one identity suffices for an arbitrary symmetric third tensor. -/
theorem symmetric_third_tensor_cancellation
    (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (hL : ∀ x : ι → ℝ, ∑ i, x i • L i (fun j k => x j * x k) = 0)
    (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k)
    (h23 : ∀ i j k, T i j k = T i k j) :
    ∑ i, L i (T i) = 0 := by
  have hB (x : ι → ℝ) :
      coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x = 0 := by
    rw [coefficientTrilinear_diagonal, hL]
  have h := trilinear_symmetric_contraction_zero
    (coefficientTrilinear (fun i j k => L i (Matrix.single j k 1))) hB
    (fun i => Pi.single i 1) T h12 h23
  simp only [coefficientTrilinear_single, cubicContraction] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  apply Finset.sum_congr rfl
  intro i _
  exact linearMap_matrix_expansion (L i) (T i)

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The algebraic principal symbol of divergence of a Hessian cofactor. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

omit [DecidableEq m] [DecidableEq s] in
theorem hessianSymbol_rankOne (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (ξ : m × s → ℝ) (b : m) :
    (∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r)) =
      (star (gradientMap e ξ) ᵥ* D (outer (gradientMap e ξ))) b := by
  simp only [hessianSymbolComponent, LinearMap.coe_mk, AddHom.coe_mk,
    hessianMap_rankOne, Fintype.sum_prod_type, Matrix.vecMul, dotProduct,
    Pi.star_apply, gradientMap, star_sum, Quaternion.star_smul, Finset.sum_mul,
    smul_mul_assoc]

/-- The exact algebraic cancellation used for the divergence of a Hessian cofactor.
The hypothesis is only a property of its linearized matrix map; all differential
information is contained in the symmetric third tensor `T`. -/
theorem hessian_cofactor_symbol_zero (e : s → Q)
    (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (hD : ∀ g : m → Q, star g ᵥ* D (outer g) = 0)
    (T : (m × s) → (m × s) → (m × s) → ℝ)
    (h12 : ∀ p q r, T p q r = T q p r)
    (h23 : ∀ p q r, T p q r = T p r q) (b : m) :
    strongDivergence e (fun p => D (hessianMap e (T p))) b = 0 := by
  have hL (ξ : m × s → ℝ) :
      ∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r) = 0 := by
    rw [hessianSymbol_rankOne, hD]
    rfl
  have h := symmetric_third_tensor_cancellation
    (fun p => hessianSymbolComponent e D p b) hL T h12 h23
  simpa only [strongDivergence, Fintype.sum_prod_type, hessianSymbolComponent,
    LinearMap.coe_mk, AddHom.coe_mk] using h

end OAI.Analysis.Calculus.Quaternion
end
end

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

theorem thirdDerivative_swap12 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h := ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by norm_num)).eq u v
  exact congrArg (fun L => L w) h

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

theorem thirdDerivative_swap23 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have heq : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[nhds x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := congrArg (fun L : E →L[ℝ] F => L u) (heq.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_second_apply hf] using h

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_DirectionalHessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hessian conservation along arbitrary fixed real directions. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalRealHessian d f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (d q)).flip (d r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [directionalRealHessian] using!
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (d q) x)).clm_apply
      (hasFDerivAt_const (d r) x)

omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalRealHessian d f) x (d p) = directionalThirdTensor d f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : m × s) :=
    (hH.clm_apply (differentiableAt_const (d q))).clm_apply (differentiableAt_const (d r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y (d q) (d r)) x (d p) :
      (m × s) → (m × s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _

omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalHessian e d f)
      ((hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x)) x := by
  simpa only using! (hessianCLM e).hasFDerivAt.comp x
    (hasFDerivAt_directionalRealHessian d hf).differentiableAt.hasFDerivAt

omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalHessian e d f) x (d p) =
      hessianMap e (directionalThirdTensor d f x p) := by
  have hF : fderiv ℝ (directionalHessian e d f) x =
      (hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x) := by
    simpa only using! (hasFDerivAt_directionalHessian e d hf).fderiv
  rw [hF]
  change hessianMap e (fderiv ℝ (directionalRealHessian d f) x (d p)) = _
  rw [fderiv_directionalRealHessian d hf]

/-- Conservation for a differentiable matrix function whose linearized cubic
symbol vanishes. This lemma is specialized to the actual Moore cofactor below. -/
theorem directionalHessian_conservation (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (C : Matrix m m Q → Matrix m m Q)
    (hC : DifferentiableAt ℝ C (directionalHessian e d f x))
    (hnull : ∀ g : m → Q,
      star g ᵥ* (fderiv ℝ C (directionalHessian e d f x) (outer g)) = 0) (b : m) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p)) b = 0 := by
  have hd (p : m × s) :
      fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p) =
        fderiv ℝ C (directionalHessian e d f x)
          (hessianMap e (directionalThirdTensor d f x p)) := by
    have hF : fderiv ℝ (fun y => C (directionalHessian e d f y)) x =
        (fderiv ℝ C (directionalHessian e d f x)).comp
          (fderiv ℝ (directionalHessian e d f) x) := by
      simpa only [Function.comp_def] using!
        fderiv_comp x hC (hasFDerivAt_directionalHessian e d hf).differentiableAt
    rw [hF]
    simp only [ContinuousLinearMap.comp_apply, fderiv_directionalHessian e d hf]
  simp only [hd]
  apply hessian_cofactor_symbol_zero e (fderiv ℝ C (directionalHessian e d f x)).toLinearMap
    hnull (directionalThirdTensor d f x)
  · intro p q r
    exact thirdDerivative_swap12 hf _ _ _
  · intro p q r
    exact thirdDerivative_swap23 hf _ _ _

end OAI.Analysis.Calculus.Quaternion
end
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

theorem outerVariation_isHermitian {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    (outerVariation v w).IsHermitian := by
  change (outerVariation v w)ᴴ = outerVariation v w
  simp only [outerVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    star_star, add_comm]

theorem hasDerivAt_outer {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    HasDerivAt (fun s : ℝ ↦ OAI.Analysis.Calculus.Quaternion.outer (v + s • w)) (outerVariation v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hi : HasDerivAt (fun s : ℝ ↦ v i + s • w i) (w i) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hj : HasDerivAt (fun s : ℝ ↦ v j + s • w j) (w j) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w j)).const_add (v j) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hstar := quaternionStarCLM.hasFDerivAt.comp_hasDerivAt 0 hj
  change HasDerivAt (fun s : ℝ ↦ star (v j + s • w j)) (star (w j)) 0 at hstar
  have hprod := hi.mul hstar
  change HasDerivAt (fun s : ℝ ↦ (v i + s • w i) * star (v j + s • w j))
    (w i * star (v j + 0 • w j) + (v i + 0 • w i) * star (w j)) 0 at hprod
  simpa only [OAI.Analysis.Calculus.Quaternion.outer, outerVariation, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using hprod

theorem mooreDifferential_outerVariation_update {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (outerVariation v w) =
      mooreDifferential n A (outerVariation v w) := by
  by_cases ht : t = 0
  · simp [ht]
  have hL : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
      (mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (t • outerVariation v w)) 0 := by
    let F : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s ↦ A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ F s i j) ((t • outerVariation v w) i j) 0 := by
      have ho := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_outer v w) i) j
      change HasDerivAt (fun s ↦ A i j + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w) i j)
        (t • outerVariation v w i j) 0
      exact (ho.const_smul t).const_add (A i j)
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_mooreDet_path n F (t • outerVariation v w) 0 hentry
  have hR := (((mooreDifferentialCLM n A).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_outer v w)).const_mul t).const_add (mooreDet n A)
  change HasDerivAt (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
    (t * mooreDifferential n A (outerVariation v w)) 0 at hR
  have heq : (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) =
      (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) := by
    funext s
    exact mooreDet_add_outer_differential A (v + s • w) t
  rw [heq] at hL
  have he := hL.unique hR
  rw [mooreDifferential_smul] at he
  exact mul_left_cancel₀ ht he

theorem realTrace_mul_vecMulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) :
    realTrace (C * vecMulVec v (star w)) = (star w ⬝ᵥ C *ᵥ v).re := by
  rw [Matrix.mul_vecMulVec]
  change (∑ i, (C *ᵥ v) i * star (w i)).re = (∑ i, star (w i) * (C *ᵥ v) i).re
  simp only [quaternion_re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ quaternion_re_mul_comm _ _)

theorem hermitian_dotProduct_real_swap {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    (star v ⬝ᵥ C *ᵥ w).re = (star w ⬝ᵥ C *ᵥ v).re := by
  have hCe : Cᴴ = C := hC
  have hs : star (star w ⬝ᵥ C *ᵥ v) = star v ⬝ᵥ C *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_dotProduct_star, Matrix.star_vecMul,
      star_star, hCe]
  rw [← hs]
  simp

theorem realTrace_mul_outerVariation {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    realTrace (C * outerVariation v w) = 2 * (star w ⬝ᵥ C *ᵥ v).re := by
  rw [outerVariation, Matrix.mul_add, realTrace_add, realTrace_mul_vecMulVec,
    realTrace_mul_vecMulVec, hermitian_dotProduct_real_swap C hC v w]
  ring

/-- A rank-one cofactor update annihilates the updating vector exactly, before
taking any derivative. This includes singular and indefinite backgrounds. -/
theorem mooreCofactor_outer_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) *ᵥ v = mooreCofactor n A *ᵥ v := by
  let C := mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) - mooreCofactor n A
  have hC : C.IsHermitian :=
    (mooreCofactor_isHermitian n _).sub (mooreCofactor_isHermitian n _)
  have hzero (w : Fin n → Quaternion ℝ) : 2 * (star w ⬝ᵥ C *ᵥ v).re = 0 := by
    rw [← realTrace_mul_outerVariation C hC v w]
    dsimp only [C]
    rw [Matrix.sub_mul, realTrace_sub,
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreDifferential_outerVariation_update, sub_self]
  have hz : C *ᵥ v = 0 := by
    by_contra hn
    have hI : (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))).PosDef := by
      rw [complexify_one]
      exact Matrix.PosDef.one
    have hp := (complexify_posDef_iff isHermitian_one).mp hI (C *ᵥ v) hn
    rw [quaternionForm_eq_dotProduct, Matrix.one_mulVec] at hp
    linarith [hzero (C *ᵥ v)]
  exact sub_eq_zero.mp (by simpa only [C, Matrix.sub_mulVec] using hz)

theorem mooreCofactor_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    star v ᵥ* mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = star v ᵥ* mooreCofactor n A := by
  have h := congrArg star (mooreCofactor_outer_mulVec A v t)
  have hC₀ : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  have hC₁ : (mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v))ᴴ = mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) :=
    mooreCofactor_isHermitian n _
  simpa only [Matrix.star_mulVec, hC₀, hC₁] using h

/-- The cofactor's actual Fréchet differential satisfies the rank-one
annihilation identity in the left orientation of quaternionic divergence. -/
theorem mooreCofactor_fderiv_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ A + s • OAI.Analysis.Calculus.Quaternion.outer v) (OAI.Analysis.Calculus.Quaternion.outer v) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.Analysis.Calculus.Quaternion.outer v)).const_add A using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hC := ((contDiff_mooreCofactor n 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) A
  have hC' : HasFDerivAt (mooreCofactor n) (fderiv ℝ (mooreCofactor n) A)
      (A + (0 : ℝ) • OAI.Analysis.Calculus.Quaternion.outer v) := by
    simpa only [zero_smul, add_zero] using! hC.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      hC'.comp_hasDerivAt 0 hcurve
  have hl := (fixedVecMulCLM (star v)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
    (star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v))) 0 at hl
  have hc : HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v)) 0 0 := by
    simpa only [mooreCofactor_outer_vecMul] using
      hasDerivAt_const (0 : ℝ) (star v ᵥ* mooreCofactor n A)
  exact hl.unique hc

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorDivergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The unconditional divergence identity for the actual Moore cofactor of a
quaternionic Hessian. No definiteness or nonsingularity hypothesis is used. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise

theorem mooreCofactor_directionalHessian_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (d : Fin n × s → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (directionalHessian e d f y)) x (d p))
      b = 0 := by
  apply directionalHessian_conservation e d hf (OAI.LinearAlgebra.Moore.mooreCofactor n)
  · exact (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).differentiable (by norm_num) _
  · intro g
    exact OAI.LinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul _ g

/-- Proposition (cofactor-divergence): the Moore cofactor of a `C³` real
function's quaternionic Hessian has zero strong quaternionic divergence.
The slots may be either the manuscript's three-slot or four-slot system. -/
theorem mooreCofactor_quaternionHessian_divergence
    {n s : ℕ} (e : Fin s → Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y)) x
        (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 :=
  mooreCofactor_directionalHessian_divergence e OAI.Analysis.PDE.Dirichlet.coordinateVector hf b

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real coefficient contractions for the quaternionic Green identities. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

theorem quaternion_re_triple_cycle (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, OAI.LinearAlgebra.Moore.quaternion_re_mul_comm]
  rw [mul_assoc]

theorem realTrace_hessianMap_transpose {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H q p := by
  simp only [OAI.LinearAlgebra.Moore.realTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.hessianMap,
    Finset.mul_sum, mul_smul_comm, OAI.LinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul,
    OAI.Analysis.Calculus.Quaternion.realCoefficients, Fintype.sum_prod_type, quaternion_re_triple_cycle]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]

theorem realTrace_hessianMap {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H p q := by
  rw [realTrace_hessianMap_transpose]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]

theorem realCoefficients_quadratic {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * ξ q)) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re := by
  let H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ := fun p q ↦ ξ p * ξ q
  have hH : H.IsSymm := by
    apply Matrix.ext
    intro p q
    exact mul_comm _ _
  have he := realTrace_hessianMap A e H hH
  rw [show OAI.Analysis.Calculus.Quaternion.hessianMap e H = OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) from OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e ξ,
    OAI.LinearAlgebra.Moore.realTrace_mul_outer] at he
  exact he.symm

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Genuine integration by parts for compactly supported test functions.
These lemmas use Haar integration, rather than postulating a Green identity. -/

noncomputable section

namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory Measure
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- Integration by parts against one compactly supported `C¹` test. The
other function need not have compact support. -/
theorem integral_directional_by_parts {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport u) (d : E) :
    (∫ x, u x * fderiv ℝ v x d ∂μ) =
      -(∫ x, fderiv ℝ u x d * v x ∂μ) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_directional hu d).mul hv.continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ d).mul_right
  · exact (hu.continuous.mul (continuous_directional hv d)).integrable_of_hasCompactSupport
      hs.mul_right
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hs.mul_right
  · intro x _
    exact hu.differentiable (by norm_num) x
  · intro x _
    exact hv.differentiable (by norm_num) x

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenCofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual quaternionic cofactor Green identity for compactly supported tests. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem fderiv_realCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s)
    {A : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x v =
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (fderiv ℝ A x v) p q := by
  have h := ((realCoefficientCLM e p q).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

theorem contDiff_quaternionHessian_one {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Divergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Elliptic

theorem mooreRealMatrix_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (mooreRealMatrix A).IsSymm :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm OAI.Analysis.Calculus.Quaternion.fourSlots _ (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n A)

theorem mooreRealMatrix_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) =
      inner ℝ v (detRealOperator A v) := by
  rw [detRealOperator_symbol]
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n A) p q * (v p * v q)) = _
  rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic, ← OAI.LinearAlgebra.Moore.realTrace_mul_outer,
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n A _ (OAI.Analysis.Calculus.Quaternion.outer_isHermitian _)]

theorem mooreRealMatrix_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {w : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    indexedNondivergenceOperator (fun y ↦ mooreRealMatrix (A y)) w x =
      mooreLinearization A w x := by
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n (A x)) p q *
    realHessian w x p q) = _
  rw [← OAI.Analysis.PDE.Green.realTrace_hessianMap _ OAI.Analysis.Calculus.Quaternion.fourSlots _ (realHessian_isSymm hw)]
  exact OAI.LinearAlgebra.Moore.mooreCofactor_pairing n (A x) _ (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hw)

/-- The symmetric real coefficients have zero column divergence for every
C³ potential. This is the conservation law needed to identify the weak
variational equation with the nondivergence-form linearization. -/
theorem mooreRealMatrix_divergence {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (x : CoordinateSpace n 4) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  have hA : ContDiff ℝ 1 (fun y ↦ OAI.LinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  change (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots
    (OAI.LinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) p q) x (coordinateVector p)) = 0
  simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient OAI.Analysis.Calculus.Quaternion.fourSlots _ _ (hA.differentiable one_ne_zero x)]
  exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero OAI.Analysis.Calculus.Quaternion.fourSlots _
    (fun b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt b) q

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Matrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.Normed.Function.Holder

theorem contDiff_mooreRealMatrix (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreRealMatrix (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (OAI.Analysis.PDE.Green.realCoefficientCLM OAI.Analysis.Calculus.Quaternion.fourSlots p q).contDiff.comp (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n k)

theorem mooreRealMatrix_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    star (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ)) =
      inner ℝ v (detRealOperator A v) := by
  rw [← mooreRealMatrix_quadratic]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientFirstNormedGroup
attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientFirstNormedSpace
attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientSecondNormedGroup
attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientSecondNormedSpace
theorem contDiff_quaternionHessian_smooth
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hD₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  exact (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.comp hD₂

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Elliptic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module InnerProductSpace
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem elliptic_lower_bound_of_norm_sub_le
    (A B : H →L[ℝ] H) {lam ε : ℝ}
    (hA : ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A v)) (hAB : ‖A-B‖ ≤ ε) (v : H) :
    (lam-ε)*‖v‖^2 ≤ inner ℝ v (B v) := by
  have hi : inner ℝ v (A v)-inner ℝ v (B v) ≤ ε*‖v‖^2 := by
    calc
      inner ℝ v (A v)-inner ℝ v (B v) = inner ℝ v ((A-B) v) := by
        simp only [sub_apply,inner_sub_right]
      _ ≤ |inner ℝ v ((A-B) v)| := le_abs_self _
      _ ≤ ‖v‖*‖(A-B) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖*(‖A-B‖*‖v‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖v‖*(ε*‖v‖) := by gcongr
      _ = ε*‖v‖^2 := by ring
  nlinarith [hA v]

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- Uniform convergence on compact sets retains coercivity on one fixed
open neighborhood of a compact set, for a common tail of the sequence. -/
theorem compact_elliptic_neighborhood
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) {K : Set E} (_ : IsCompact K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ cthickening 1 K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  let O : Set E := ⋃ x : K, ball (x : E) 1 ∩ A ⁻¹' ball (A x) (lam/4)
  have ho : IsOpen O := isOpen_iUnion (fun x ↦ isOpen_ball.inter (hA.isOpen_preimage _ isOpen_ball))
  have hKO : K ⊆ O := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,⟨by simp,by simpa using (by linarith : (0 : ℝ) < lam/4)⟩⟩
  have hOT : O ⊆ cthickening 1 K := by
    intro x hx
    obtain ⟨y,hy,_⟩ := mem_iUnion.mp hx
    exact ((closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr y.property))) (ball_subset_closedBall hy)
  have hc' := Metric.tendstoUniformlyOn_iff.mp hc (lam/4) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc'
  refine ⟨O,ho,hKO,hOT,N,?_⟩
  intro j hj x hx v
  obtain ⟨y,hy,hyA⟩ := mem_iUnion.mp hx
  have hxy : ‖A y-a j x‖ ≤ lam/2 := by
    have h₁ : ‖A y-A x‖ < lam/4 := by
      simpa only [mem_preimage,mem_ball,dist_eq_norm,norm_sub_rev] using hyA
    have h₂ : ‖A x-a j x‖ < lam/4 := by
      simpa only [dist_eq_norm] using hN j hj x (hOT hx)
    exact (norm_sub_le_norm_sub_add_norm_sub (A y) (A x) (a j x)).trans (by linarith)
  have h := elliptic_lower_bound_of_norm_sub_le (A y) (a j x) (hell y y.property) hxy v
  convert h using 1 <;> first | rfl | ring

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open OAI.Analysis.PDE.Dirichlet

omit [ProperSpace E] in
/-- Saturation of the same coercive neighborhood by the given lattice.
No compactness of the full periodic domain is asserted. -/
theorem periodic_elliptic_neighborhood
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) (hap : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j))
    {K D : Set E} (hK : IsCompact K)
    (hrep : ∀ x ∈ D, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ D ⊆ O ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  obtain ⟨W,hW,hKW,_,N,hN⟩ := compact_elliptic_neighborhood A hA a hK hc hlam hell
  let O : Set E := ⋃ l : Submodule.span ℤ (range b), (fun x ↦ e.symm ((l : P),0)+x) ⁻¹' W
  have ho : IsOpen O := isOpen_iUnion (fun l ↦ hW.preimage (continuous_const.add continuous_id))
  refine ⟨O,ho,?_,N,?_⟩
  · intro x hx
    let l : Submodule.span ℤ (range b) := -ZSpan.floor b (e x).1
    apply mem_iUnion.mpr
    refine ⟨l,?_⟩
    change e.symm ((l : P),0)+x ∈ W
    have heq : e.symm ((l : P),0)+x = OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x := by
      rw [← OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
      simp only [l,OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
    rw [heq]
    exact hKW (hrep x hx)
  · intro j hj x hx v
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    have h := hN j hj (e.symm ((l : P),0)+x) hl v
    have hp := hap j x l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at hp
    rwa [hp] at h

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Positive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

theorem compact_positive_cofactor_lower {n : ℕ} (hn : 1 ≤ n)
    {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K, ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
      lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v) := by
  by_cases hne : K.Nonempty
  · have hA : Continuous (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) :=
      (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
    apply OAI.Analysis.PDE.Dirichlet.uniform_positive_quadratic_lower hK hne (OAI.Analysis.PDE.Dirichlet.fourSlot_unitSphere_nonempty hn)
      (fun x v ↦ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    · exact (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd)).continuousOn
    · intro x hx v hv
      rw [OAI.Analysis.PDE.Dirichlet.detRealOperator_symbol_eq_log _ (hpos x hx)]
      exact mul_pos (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx))
        (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol_pos _ (hpos x hx) v hv)
    · intro x hx t v
      simp only [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
      ring
  · exact ⟨1,zero_lt_one,fun x hx ↦ (hne ⟨x,hx⟩).elim⟩

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
theorem discretePeriodization_eq_self (L : T →+ E) (φ : E → ℝ) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → φ (x + L z) = 0) :
    discretePeriodization L φ x = φ x := by
  classical
  unfold discretePeriodization
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

theorem contDiff_discretePeriodization_order (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} {q : ℕ} (hφ : ContDiff ℝ q φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ q (OAI.Analysis.PDE.Variational.discretePeriodization L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,hU,hfin⟩ := OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc x
  have heq : OAI.Analysis.PDE.Variational.discretePeriodization L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y,hne,hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq

omit [NormedSpace ℝ E] in
theorem summable_discrete_translates (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf

theorem contDiff_smoothReciprocal : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : smoothReciprocal =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [smoothReciprocal,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)

theorem smoothReciprocal_mul {t : ℝ} (ht : 1 ≤ t) : smoothReciprocal t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [smoothReciprocal,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Average
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

/-- Smooth weighted periodization with a harmless smooth reciprocal away
from the closed domain. No positivity is required outside that domain. -/
theorem exists_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {q : ℕ} {K : Set E} (hK : ∀x ∈ K, ∀z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hg : ContDiff ℝ q g) (hgu : ∀x ∈ K, g x = u x)
    (hρ : ContDiff ℝ q ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀x, 0 ≤ ρ x) (hρ1 : ∀x ∈ K, ∃z, ρ (x + L z) = 1) :
    ∃f : E → ℝ, ContDiff ℝ q f ∧
      (∀x z, f (x + L z) = f x) ∧ ∀x ∈ K, f x = u x := by
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ q D := contDiff_discretePeriodization_order L hL hρ hρc
  have hBc : ContDiff ℝ q B :=
    contDiff_discretePeriodization_order L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    ((contDiff_smoothReciprocal.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑'z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local representatives need only be smooth on their open patches. -/
theorem exists_contDiff_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_smooth_compact_one_on_compact {C : Set E} (hC : IsCompact C) :
    ∃ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀x, 0 ≤ ρ x) ∧ ∀x ∈ C, ρ x = 1 := by
  obtain ⟨R,hR,hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball,dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,E)) hC.isClosed hsub (n := (⊤ : ℕ∞))
  refine ⟨ρ,?_,?_,fun x ↦ (hρ x).1,fun x hx ↦ hρ1.self_of_nhdsSet x hx⟩
  · exact contMDiff_iff_contDiff.mp ρ.contMDiff
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hρ0

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

theorem exists_periodic_contDiff_extension_of_local_on
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local_on hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Wave_Compatibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Wave

/-- Duality of the inverse Fourier integral against a Schwartz test function. -/
theorem inverseFourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕⁻ φ) ξ * g ξ) = ∫ x, φ x * (𝓕⁻ g) x := by
  have hL : (-(innerₗ (Space n))).flip = -(innerₗ (Space n)) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ (Space n)))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar
    (by
      change Continuous (fun z : Space n × Space n ↦ -(inner ℝ z.1 z.2))
      exact continuous_inner.neg)
    φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕⁻ φ) ξ = (𝓕⁻ (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourierInv_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (-(innerₗ (Space n))) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (-(innerₗ (Space n))) g x
  simpa only [smul_eq_mul] using h

/-- Distributional duality identifies the inverse L² transform on test functions. -/
theorem inverseFourierL2_integral_pairing {n : ℕ} (g : WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =
      ∫ ξ, (𝓕⁻ φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  change (∫ ξ, (𝓕⁻ φ) ξ * g ξ) =
    ∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x at h
  exact h.symm

/-- For L¹ ∩ L² data, the classical inverse Fourier integral represents
the inverse unitary L² Fourier transform. -/
theorem inverseFourierL2_coe {n : ℕ} (g : WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =ᵐ[volume]
      𝓕⁻ (g : Space n → ℂ) := by
  have hc : Continuous (𝓕⁻ (g : Space n → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (inverseFourierL2_integral_pairing g φ).trans
    (inverseFourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h

end OAI.Analysis.Fourier.Wave
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_FourierCompatibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem fourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Space n))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕 φ) ξ = (𝓕 (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ (Space n)) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Space n)) g x
  simpa only [smul_eq_mul] using h

theorem fourierL2_integral_pairing {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =
      ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm

/-- The ordinary Fourier integral and the unitary L² Fourier transform agree
for every L¹ ∩ L² function, without a smoothness assumption. -/
theorem fourierL2_coe {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =ᵐ[volume]
      𝓕 (g : Space n → ℂ) := by
  have hc : Continuous (𝓕 (g : Space n → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourierL2_integral_pairing g φ).trans
    (fourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_MultiplierCompatibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem continuous_fourier_of_integrable {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous

theorem fourier_toLp_ae {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (fun ξ ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) =ᵐ[volume] 𝓕 f := by
  have hc := hf2.coeFn_toLp
  have hi : Integrable ((hf2.toLp f) : Space n → ℂ) := hf.congr hc.symm
  exact (fourierL2_coe _ hi).trans (Filter.Eventually.of_forall
    (fun ξ ↦ Real.fourier_congr_ae hc ξ))

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_FourierRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

/-- Fourier inversion almost everywhere for L¹ ∩ L² data whose classical
Fourier transform is integrable. No continuity of the input is assumed. -/
theorem ae_fourierInv_fourier {d : ℕ} {f : Space d → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hF : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  let u : OAI.Analysis.Fourier.Wave.WaveL2 d := hf₂.toLp f
  let F : OAI.Analysis.Fourier.Wave.WaveL2 d := (Lp.fourierTransformₗᵢ (Space d) ℂ) u
  have hFAE : (F : Space d → ℂ) =ᵐ[volume] 𝓕 f :=
    OAI.Analysis.Fourier.BochnerRiesz.fourier_toLp_ae hf hf₂
  have hFi : Integrable (F : Space d → ℂ) := hF.congr hFAE.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe F hFi
  have hInv' : (u : Space d → ℂ) =ᵐ[volume] 𝓕⁻ (F : Space d → ℂ) := by
    simpa only [F, LinearIsometryEquiv.symm_apply_apply] using hInv
  exact hf₂.coeFn_toLp.symm.trans (hInv'.trans
    (Eventually.of_forall fun x ↦ Real.fourierInv_congr_ae hFAE x))

/-- Integrable Fourier moments produce an actual smooth representative
of L¹ ∩ L² data, not a regularity assumption on the chosen representative. -/
theorem exists_contDiff_representative_of_fourier_moments {d : ℕ} {N : ℕ∞}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hF : ∀ k : ℕ, k ≤ N → Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖𝓕 f ξ‖)) :
    ∃ g : Space d → ℂ, ContDiff ℝ N g ∧ f =ᵐ[volume] g := by
  refine ⟨𝓕⁻ (𝓕 f), ?_, ?_⟩
  · have hc : ContDiff ℝ N (𝓕 (𝓕 f)) := Real.contDiff_fourier hF
    have heq : 𝓕⁻ (𝓕 f) = fun x ↦ 𝓕 (𝓕 f) (-x) := by
      funext x
      exact Real.fourierInv_eq_fourier_neg _ _
    rw [heq]
    exact hc.comp contDiff_neg
  · have hFi : Integrable (𝓕 f) := by
      apply (integrable_norm_iff (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable).mp
      simpa only [pow_zero, one_mul] using hF 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    exact ae_fourierInv_fourier hf hf₂ hFi

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_FourierDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

/-- A polynomial decay bound of order strictly above dimension plus the
moment order makes that Fourier moment integrable. -/
theorem integrable_moment_of_polynomial_decay {d k m : ℕ} {F : Space d → ℂ}
    (hF : AEStronglyMeasurable F) {C : ℝ} (_ : 0 ≤ C)
    (hk : d + m < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ C) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ m * ‖F ξ‖) := by
  have hdim : (Module.finrank ℝ (Space d) : ℝ) < (k : ℝ) - m := by
    have hcast : (d : ℝ) + m < k := by exact_mod_cast hk
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using (lt_sub_iff_add_lt.mpr hcast)
  have hw : Integrable (fun ξ : Space d ↦ C * (1 + ‖ξ‖) ^ (-((k : ℝ) - m))) :=
    (integrable_one_add_norm (μ := volume) hdim).const_mul C
  apply hw.mono' ((continuous_norm.pow m).aestronglyMeasurable.mul hF.norm)
  exact Eventually.of_forall fun ξ ↦ by
    have hb : 0 < 1 + ‖ξ‖ := by positivity
    have hbp : 0 < (1 + ‖ξ‖) ^ k := pow_pos hb k
    have hdiv : ‖F ξ‖ ≤ C / (1 + ‖ξ‖) ^ k := by
      apply (le_div_iff₀ hbp).mpr
      simpa only [mul_comm] using hbound ξ
    have hm : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m := by
      apply pow_le_pow_left₀ (norm_nonneg ξ)
      linarith
    have hpow : (1 + ‖ξ‖) ^ (-((k : ℝ) - m)) =
        (1 + ‖ξ‖) ^ m / (1 + ‖ξ‖) ^ k := by
      rw [neg_sub, Real.rpow_sub hb, Real.rpow_natCast, Real.rpow_natCast]
    calc
      ‖‖ξ‖ ^ m * ‖F ξ‖‖ = ‖ξ‖ ^ m * ‖F ξ‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (1 + ‖ξ‖) ^ m * (C / (1 + ‖ξ‖) ^ k) :=
        mul_le_mul hm hdiv (norm_nonneg _) (by positivity)
      _ = C * (1 + ‖ξ‖) ^ (-((k : ℝ) - m)) := by rw [hpow]; ring

/-- The non-sharp strict threshold `k > d + q` is sufficient for a C^q
representative. The decay bound is the conclusion to be supplied by the
weak-derivative identities, not a smoothness hypothesis on the input. -/
theorem exists_contDiff_representative_of_polynomial_fourier_decay {d k q : ℕ}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hk : d + q < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖𝓕 f ξ‖ ≤ C) :
    ∃ g : Space d → ℂ, ContDiff ℝ q g ∧ f =ᵐ[volume] g := by
  apply exists_contDiff_representative_of_fourier_moments (N := q) hf hf₂
  intro m hm
  have hm' : m ≤ q := by exact_mod_cast hm
  exact integrable_moment_of_polynomial_decay
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable hC (by omega) hbound

end OAI.Analysis.Normed.Function.Sobolev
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

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Poincare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A concrete cell Poincaré inequality.  Only one transverse zero trace is
needed; no artificial boundary condition is imposed on the periodic faces. -/

open Set _root_.MeasureTheory
open scoped ContDiff
noncomputable section

namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Green

variable {m : ℕ}

theorem cell_weighted_energy_identity
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b) (j : Fin (m + 1))
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) =
      -(∫ x in Icc a b, 2 * u x * (x j - a j) * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x ↦ if i = j then x j - a j else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i = j
    · subst i
      have h : ContDiff ℝ 1 (fun x : Fin (m + 1) → ℝ ↦ x j - a j) :=
        (contDiff_apply ℝ ℝ j).sub contDiff_const
      simpa [F] using h
    · simpa only [F, ite_eq_right hi] using (contDiff_const : ContDiff ℝ 1 (fun _ :
        (Fin (m + 1) → ℝ) ↦ (0 : ℝ)))
  have hdF (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 1 := by
    have hj : HasFDerivAt (F j)
        (ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) x := by
      simpa [F] using
        (ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.sub_const (a j)
    rw [Finset.sum_eq_single j]
    · rw [hj.fderiv]
      simp
    · intro i _ hij
      simp [F, hij]
    · simp
  have hdu (x : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun y ↦ u y ^ 2) x (Pi.single j 1) =
        2 * u x * fderiv ℝ u x (Pi.single j 1) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hid := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF (hu.pow 2) (by
    intro i y hy
    by_cases hij : i = j
    · subst i
      simp [F, hzero y hy]
    · simp [F, hij])
  simp only [hdF, mul_one] at hid
  convert hid using 2
  all_goals try with_reducible_and_instances rfl
  congr 1
  funext x
  simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, hdu]
  ring

theorem cell_poincare_directional
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b) (j : Fin (m + 1))
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) ≤
      4 * (b j - a j) ^ 2 * (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) := by
  let d := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hd : Continuous d := OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)
  have hsq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) :=
    (hu.continuous.pow 2).integrableOn_Icc
  have hdsq : IntegrableOn (fun x ↦ d x ^ 2) (Icc a b) := (hd.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun x ↦ -(2 * u x * (x j - a j) * d x)) (Icc a b) :=
    ((((continuous_const.mul hu.continuous).mul ((continuous_apply j).sub continuous_const)).mul
      hd).neg).integrableOn_Icc
  have hbnd (x : Fin (m + 1) → ℝ) (hx : x ∈ Icc a b) :
      -(2 * u x * (x j - a j) * d x) ≤
        (1 / 2 : ℝ) * u x ^ 2 + 2 * (b j - a j) ^ 2 * d x ^ 2 := by
    have ht : 0 ≤ x j - a j := sub_nonneg.mpr (hx.1 j)
    have htL : x j - a j ≤ b j - a j := sub_le_sub_right (hx.2 j) (a j)
    have hL : (x j - a j) ^ 2 ≤ (b j - a j) ^ 2 :=
      pow_le_pow_left₀ ht htL 2
    have hs := sq_nonneg (u x + 2 * (x j - a j) * d x)
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (d x))
    nlinarith
  have hi := setIntegral_mono_on hw
    ((hsq.const_mul (1 / 2 : ℝ)).add (hdsq.const_mul (2 * (b j - a j) ^ 2)))
    measurableSet_Icc hbnd
  simp only [Pi.add_apply] at hi
  rw [integral_neg, ← cell_weighted_energy_identity a b hab j hu hzero,
    integral_add (hsq.const_mul (1 / 2 : ℝ))
      (hdsq.const_mul (2 * (b j - a j) ^ 2)), integral_const_mul, integral_const_mul] at hi
  change (∫ x in Icc a b, u x ^ 2) ≤
    4 * (b j - a j) ^ 2 * (∫ x in Icc a b, d x ^ 2)
  linarith

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CellL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem cell_poincare_gradient
    (a b : CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    ‖cellToL2 a b u hu.continuous‖ ≤
      (2 * (b j - a j)) * ‖cellToL2 a b (cellGradient u) (continuous_cellGradient hu)‖ := by
  have hp := cell_poincare_directional a b hab j hu hzero
  have hdir : (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) ≤
      ∫ x in Icc a b, ‖cellGradient u x‖ ^ 2 := by
    apply setIntegral_mono_on
      ((OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)).pow 2).integrableOn_Icc
      (((continuous_cellGradient hu).norm).pow 2).integrableOn_Icc measurableSet_Icc
    intro x _
    change (fderiv ℝ u x (Pi.single j 1)) ^ 2 ≤ ‖cellGradient u x‖ ^ 2
    have hn := PiLp.norm_apply_le (cellGradient u x) j
    simpa only [cellGradient_apply, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hv := norm_sq_cellToL2 a b u hu.continuous
  simp only [Real.norm_eq_abs, sq_abs] at hv
  have hg := norm_sq_cellToL2 a b (cellGradient u) (continuous_cellGradient hu)
  have hc : 0 ≤ 4 * (b j - a j) ^ 2 := by positivity
  have hsq := hp.trans (mul_le_mul_of_nonneg_left hdir hc)
  rw [← hv, ← hg] at hsq
  have hL : 0 ≤ b j - a j := sub_nonneg.mpr (hab j)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [hsq]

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

theorem fderiv_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : E) (h : ℝ) {u : E → F}
    (hu : Differentiable ℝ u) (x w : E) :
    fderiv ℝ (differenceQuotient v h u) x w =
      differenceQuotient v h (fun y ↦ fderiv ℝ u y w) x := by
  have ht : HasFDerivAt (fun y : E ↦ y + h • v) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const _
  have hd := (((hu (x + h • v)).hasFDerivAt.comp x ht).sub
    (hu x).hasFDerivAt).const_smul (h⁻¹)
  change fderiv ℝ (h⁻¹ • ((u ∘ fun y ↦ y + h • v) - u)) x w = _
  rw [hd.fderiv]
  simp [differenceQuotient]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_DifferenceBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform difference-quotient estimates from the actual line integral. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak

theorem norm_unit_interval_integral_sq_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → F) (hf : Continuous f) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hc : ConvexOn ℝ univ (fun y : F ↦ ‖y‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) (hf.intervalIntegrable 0 1).1
    ((hf.norm.pow 2).intervalIntegrable 0 1).1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_differenceQuotient_sq_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v x : E) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotient v h u x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (h • v)) v‖ ^ 2 := by
  rw [differenceQuotient_eq_integral u hu v x hh]
  apply norm_unit_interval_integral_sq_le
  exact ((hu.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

theorem norm_differenceQuotient_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v x : E) {h M : ℝ} (hh : h ≠ 0)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (h • v))‖ ≤ M) :
    ‖differenceQuotient v h u x‖ ≤ M * ‖v‖ := by
  rw [differenceQuotient_eq_integral u hu v x hh]
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + t • (h • v)) v‖ ≤ M * ‖v‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact ((fderiv ℝ u _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM t ht') (norm_nonneg v))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ]

omit [SecondCountableTopology E] in
/-- The global L² energy of a difference quotient is bounded by that of the
directional derivative, uniformly for every nonzero step.  No integrability
assumption is needed: this is an extended nonnegative integral inequality. -/
theorem lintegral_differenceQuotient_sq_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    (∫⁻ x, ENNReal.ofReal (‖differenceQuotient v h u x‖ ^ 2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let H : E → ℝ → ℝ := fun x t ↦ ‖fderiv ℝ u (x + t • (h • v)) v‖ ^ 2
  have hH : Continuous (fun z : E × ℝ ↦ H z.1 z.2) := by
    exact (((hu.continuous_fderiv one_ne_zero).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply
      continuous_const).norm.pow 2
  have hpoint (x : E) : ENNReal.ofReal (‖differenceQuotient v h u x‖ ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (H x t) ∂ν := by
    have hc : Continuous (H x) := hH.comp (continuous_const.prodMk continuous_id)
    have hi : Integrable (H x) ν := (hc.intervalIntegrable (μ := volume) 0 1).1
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg _)
    rw [← he]
    apply ENNReal.ofReal_le_ofReal
    simpa only [H, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      norm_differenceQuotient_sq_le u hu v x hh
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (H x t) ∂ν ∂μ := lintegral_mono hpoint
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (H x t) ∂μ ∂ν :=
      lintegral_lintegral_swap hH.measurable.ennreal_ofReal.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
      have he (t : ℝ) : (∫⁻ x, ENNReal.ofReal (H x t) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
        exact lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2))
          (t • (h • v))
      simp only [he, lintegral_const]
      simp [ν]

end OAI.Analysis.PDE.Weak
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

omit [NormedSpace ℝ X] in
theorem coe_translateL2 (a : X) (u : Lp V 2 μ) :
    translateL2 μ a u =ᵐ[μ] fun x ↦ u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ a)

omit [NormedSpace ℝ X] in
theorem norm_translateL2 (a : X) (u : Lp V 2 μ) : ‖translateL2 μ a u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u (measurePreserving_add_right μ a)

theorem coe_differenceQuotientL2 (v : X) (h : ℝ) (u : Lp V 2 μ) :
    differenceQuotientL2 μ v h u =ᵐ[μ] differenceQuotient v h u := by
  change (h⁻¹ • (translateL2 μ (h • v) u - u) : Lp V 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul h⁻¹ (translateL2 μ (h • v) u - u),
    Lp.coeFn_sub (translateL2 μ (h • v) u) u, coe_translateL2 μ (h • v) u] with x hx hy hz
  simp only [Pi.smul_apply, Pi.sub_apply] at hx hy
  rw [hx, hy, hz]
  rfl

theorem differenceQuotientL2_toLp (v : X) (h : ℝ) {u : X → V}
    (hu : MemLp u 2 μ) :
    differenceQuotientL2 μ v h (hu.toLp u) =
      (memLp_differenceQuotient μ v h hu).toLp (differenceQuotient v h u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    hu.coeFn_toLp
  filter_upwards [coe_differenceQuotientL2 μ v h (hu.toLp u), hu.coeFn_toLp, ht,
    (memLp_differenceQuotient μ v h hu).coeFn_toLp]
    with x hx hy hz hw
  rw [hx, hw]
  simp only [differenceQuotient, hy, hz]

variable [CompleteSpace V] [SFinite μ]
  [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem norm_differenceQuotientL2_smooth_le {u : X → V}
    (hu : ContDiff ℝ 1 u) (hu2 : MemLp u 2 μ) (v : X) {h : ℝ} (hh : h ≠ 0)
    (hd2 : MemLp (fun x ↦ fderiv ℝ u x v) 2 μ) :
    ‖differenceQuotientL2 μ v h (hu2.toLp u)‖ ≤
      ‖hd2.toLp (fun x ↦ fderiv ℝ u x v)‖ := by
  let hq := memLp_differenceQuotient μ v h hu2
  have hqs : Integrable (fun x ↦ ‖differenceQuotient v h u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hds : Integrable (fun x ↦ ‖fderiv ℝ u x v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hd2.aestronglyMeasurable).mp hd2
  have he := lintegral_differenceQuotient_sq_le μ u hu v hh
  rw [← ofReal_integral_eq_lintegral_ofReal hqs (Filter.Eventually.of_forall fun x ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hds (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)] at he
  have hi := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg _)).mp he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [differenceQuotientL2_toLp, OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral,
    OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  exact hi

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Pairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem integral_differenceQuotient_inner (μ : Measure X) [μ.IsAddRightInvariant]
    (v : X) (h : ℝ) (U Φ : X → V)
    (hzero : Integrable (fun x ↦ inner ℝ (U x) (Φ x)) μ)
    (hshift : Integrable (fun x ↦ inner ℝ (U (x + h • v)) (Φ x)) μ) :
    (∫ x, inner ℝ (differenceQuotient v h U x) (Φ x) ∂μ) =
      -(∫ x, inner ℝ (U x) (differenceQuotient v (-h) Φ x) ∂μ) := by
  have hback : Integrable (fun x ↦ inner ℝ (U x) (Φ (x - h • v))) μ := by
    have ht := hshift.comp_add_right (-(h • v))
    simpa only [neg_add_cancel_right, sub_eq_add_neg] using ht
  have htrans : (∫ x, inner ℝ (U (x + h • v)) (Φ x) ∂μ) =
      ∫ x, inner ℝ (U x) (Φ (x - h • v)) ∂μ := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun x ↦ inner ℝ (U x) (Φ (x - h • v)))
        (h • v) (μ := μ))
  have heq : (fun x ↦ inner ℝ (U x) (differenceQuotient v (-h) Φ x)) =
      fun x ↦ -(h⁻¹) * (inner ℝ (U x) (Φ (x - h • v)) - inner ℝ (U x) (Φ x)) := by
    funext x
    simp only [differenceQuotient, inv_neg, neg_smul, real_inner_smul_right,
      sub_eq_add_neg, inner_neg_right, inner_add_right]
    ring
  simp only [differenceQuotient, real_inner_smul_left, inner_sub_left]
  rw [integral_const_mul, integral_sub hshift hzero, htrans]
  change _ = -(∫ x, inner ℝ (U x) (differenceQuotient v (-h) Φ x) ∂μ)
  rw [heq, integral_const_mul, integral_sub hback hzero]
  ring

open OAI.Analysis.PDE.Variational
variable {m : ℕ}

theorem cellGradient_differenceQuotient (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (differenceQuotient v h u) x =
      differenceQuotient v h (OAI.Analysis.PDE.Variational.cellGradient u) x := by
  ext i
  exact fderiv_differenceQuotient v h hu x (Pi.single i 1)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_TestSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem tsupport_differenceQuotient_subset (u : X → ℝ) (v : X) (h : ℝ) :
    tsupport (differenceQuotient v h u) ⊆
      (fun x ↦ x + h • v) ⁻¹' tsupport u ∪ tsupport u := by
  have hs := (tsupport_smul_subset_right (fun _ : X ↦ h⁻¹)
    (fun x ↦ u (x + h • v) - u x)).trans
      (tsupport_sub (fun x ↦ u (x + h • v)) u)
  have ht : tsupport (fun x ↦ u (x + h • v)) =
      (fun x ↦ x + h • v) ⁻¹' tsupport u :=
    tsupport_comp_eq_preimage u (Homeomorph.addRight (h • v))
  rwa [ht] at hs

open OAI.Analysis.PDE.Variational
variable {m : ℕ}

theorem integrable_inner_of_memLp {Y V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure Y}
    {f g : Y → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y ↦ inner ℝ (f y) (g y)) μ := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Adjoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_differenceQuotientL2 (μ : Measure X) [μ.IsAddRightInvariant]
    (v : X) (h : ℝ) (u w : Lp V 2 μ) :
    inner ℝ (differenceQuotientL2 μ v h u) w =
      -inner ℝ u (differenceQuotientL2 μ v (-h) w) := by
  calc
    _ = ∫ x, inner ℝ (differenceQuotient v h u x) (w x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_differenceQuotientL2 μ v h u] with x hx
      rw [hx]
    _ = -(∫ x, inner ℝ (u x) (differenceQuotient v (-h) w x) ∂μ) := by
      apply integral_differenceQuotient_inner
      · exact integrable_inner_of_memLp (Lp.memLp u) (Lp.memLp w)
      · exact integrable_inner_of_memLp
          ((Lp.memLp u).comp_measurePreserving (measurePreserving_add_right μ (h • v)))
          (Lp.memLp w)
    _ = _ := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [coe_differenceQuotientL2 μ v (-h) w] with x hx
      rw [hx]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_TestLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem tendsto_differenceQuotient (φ : X → V) (hφ : Differentiable ℝ φ)
    (v x : X) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n ↦ differenceQuotient v (s n) φ x) atTop
      (𝓝 (fderiv ℝ φ x v)) := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      (hφ (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs0⟩
  simpa only [slope, sub_zero, zero_smul, add_zero, Function.comp_def, differenceQuotient,
    vsub_eq_sub]
    using hd.tendsto_slope.comp hs'

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Difference quotients of a smooth test converge inside their pairing
with an actual L¹ field, by domination from the bounded derivative. -/
theorem tendsto_integral_inner_differenceQuotient (μ : Measure X) (u φ : X → V)
    (hu : Integrable u μ) (hφ : ContDiff ℝ 1 φ) (v : X) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ φ x‖ ≤ M) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n ↦ ∫ x, inner ℝ (u x) (differenceQuotient v (s n) φ x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖ * (M * ‖v‖))
  · intro n
    exact hu.aestronglyMeasurable.inner
      (continuous_differenceQuotient v (s n) hφ.continuous).aestronglyMeasurable
  · exact hu.norm.mul_const _
  · intro n
    apply Eventually.of_forall
    intro x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_differenceQuotient_le φ hφ v x (hs0 n) (fun t _ ↦ hM _)) (norm_nonneg _))
  · apply Eventually.of_forall
    intro x
    exact tendsto_const_nhds.inner (tendsto_differenceQuotient φ
      (hφ.differentiable one_ne_zero) v x hs hs0)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_WeakCompactness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weak compactness in a real Hilbert space, retaining every scalar limit.
This will be applied to bounded difference quotients in the actual L² space. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

theorem exists_weak_limit_preserving_scalar_limits {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : H, ‖g‖ ≤ C ∧ ∀ (v : H) (l : ℝ),
      Tendsto (fun n ↦ inner ℝ (u n) v) atTop (𝓝 l) → inner ℝ g v = l := by
  let w : ℕ → WeakDual ℝ H := fun n ↦ StrongDual.toWeakDual (toDual ℝ H (u n))
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hc : IsCompact K := WeakDual.isCompact_closedBall 0 C
  have hmem : Tendsto w atTop (𝓟 K) := by
    apply tendsto_principal.mpr
    apply Eventually.of_forall
    intro n
    change toDual ℝ H (u n) ∈ Metric.closedBall 0 C
    simpa using hC n
  obtain ⟨z, hz, hcluster⟩ := hc.exists_clusterPt hmem
  let g : H := (toDual ℝ H).symm (WeakDual.toStrongDual z)
  refine ⟨g, ?_, ?_⟩
  · change WeakDual.toStrongDual z ∈ Metric.closedBall 0 C at hz
    simpa [g] using hz
  · intro v l hl
    have hlim : Tendsto (fun a : WeakDual ℝ H ↦ a v) (map w atTop) (𝓝 l) := by
      change Tendsto (fun n ↦ inner ℝ (u n) v) atTop (𝓝 l)
      exact hl
    have hc' := hcluster.map (WeakDual.eval_continuous v).continuousAt hlim
    have he : z v = l := eq_of_nhds_neBot hc'
    change (toDual ℝ H g) v = l
    simpa [g] using he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [SecondCountableTopology X] [CompleteSpace V] [IsLocallyFiniteMeasure μ] in
theorem inner_differenceQuotientL2_toLp (v : X) (h : ℝ) (u : Lp V 2 μ)
    {φ : X → V} (hφ : MemLp φ 2 μ) :
    inner ℝ (differenceQuotientL2 μ v h u) (hφ.toLp φ) =
      -(∫ x, inner ℝ (u x) (differenceQuotient v (-h) φ x) ∂μ) := by
  rw [inner_differenceQuotientL2, differenceQuotientL2_toLp, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(memLp_differenceQuotient μ v (-h) hφ).coeFn_toLp] with x hx
  rw [hx]

theorem hasWeakDerivative_of_difference_limits (u g : Lp V 2 μ)
    (hu1 : Integrable (u : X → V) μ) (v : X) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hlimit : ∀ (w : Lp V 2 μ) (l : ℝ),
      Tendsto (fun n ↦ inner ℝ (differenceQuotientL2 μ v (s n) u) w) atTop (𝓝 l) →
        inner ℝ g w = l) : HasWeakDirectionalDerivative μ v u g := by
  intro φ hφ hφs
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  have hds : HasCompactSupport (fderiv ℝ φ) := hφs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hds.isCompact_range (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hM' : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hneg : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs.neg
  have ht := (tendsto_integral_inner_differenceQuotient μ (u : X → V) φ hu1 hφ v
    hM' hneg (fun n ↦ neg_ne_zero.mpr (hs0 n))).neg
  have he := hlimit (hφ2.toLp φ) (-(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) (by
    simpa only [inner_differenceQuotientL2_toLp] using ht)
  rw [L2.inner_def] at he
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  apply integral_congr_ae
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [hx]

/-- A bounded sequence of genuine difference quotients produces a genuine
L² weak derivative.  This is the analytic compactness step in interior H². -/
theorem exists_weakDerivative_of_differenceQuotient_bound (u : Lp V 2 μ)
    (hu1 : Integrable (u : X → V) μ) (v : X) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) {C : ℝ}
    (hC : ∀ n, ‖differenceQuotientL2 μ v (s n) u‖ ≤ C) :
    ∃ g : Lp V 2 μ, ‖g‖ ≤ C ∧ HasWeakDirectionalDerivative μ v u g := by
  obtain ⟨g, hg, hlimit⟩ := exists_weak_limit_preserving_scalar_limits
    (fun n ↦ differenceQuotientL2 μ v (s n) u) hC
  refine ⟨g, hg, ?_⟩
  intro φ hφ hφs
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  have hds : HasCompactSupport (fderiv ℝ φ) := hφs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hds.isCompact_range (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hM' : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hneg : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs.neg
  have ht := (tendsto_integral_inner_differenceQuotient μ (u : X → V) φ hu1 hφ v
    hM' hneg (fun n ↦ neg_ne_zero.mpr (hs0 n))).neg
  have he := hlimit (hφ2.toLp φ) (-(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) (by
    simpa only [inner_differenceQuotientL2_toLp] using ht)
  rw [L2.inner_def] at he
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  apply integral_congr_ae
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [hx]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_SobolevWeakCompactTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
/-- Compactly supported weak data can be tested against any C¹ function:
the cutoff is identically one in a neighborhood of their common support. -/
theorem HasWeakDirectionalDerivative.test_of_compact_support
    {v : X} {u g : X → V} (h : HasWeakDirectionalDerivative μ v u g)
    {K : Set X} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hg : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    {φ : X → V} (hφ : ContDiff ℝ 1 φ) :
    (∫ x, inner ℝ (g x) (φ x) ∂μ) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  let χ : ContDiffBump (0 : X) := ⟨R, R + 1, hR, by linarith⟩
  let ψ : X → V := fun x ↦ χ x • φ x
  have hψ : ContDiff ℝ 1 ψ := χ.contDiff.smul hφ
  have hψs : HasCompactSupport ψ := χ.hasCompactSupport.smul_right
  have hlocal (x : X) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] φ := by
    have hb : x ∈ Metric.ball (0 : X) χ.rIn := by
      simpa only [Metric.mem_ball, dist_zero_right, χ] using hRK x hx
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hb] with y hy
    simp only [ψ, hy, Pi.one_apply, one_smul]
  have hleft : (∫ x, inner ℝ (g x) (ψ x) ∂μ) =
      ∫ x, inner ℝ (g x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases hxK : x ∈ K
    · rw [(hlocal x hxK).eq_of_nhds]
    · simp only [hx hxK, inner_zero_left]
  have hright : (∫ x, inner ℝ (u x) (fderiv ℝ ψ x v) ∂μ) =
      ∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [(hlocal x hxK).fderiv_eq]
    · simp only [hx hxK, inner_zero_left]
  rw [← hleft, ← hright]
  exact h ψ hψ hψs

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_SobolevWeakComplexTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
/-- The real weak derivative identity also holds against complex C¹
test functions when the two pairings are integrable. -/
theorem HasWeakDirectionalDerivative.complex_test_of_compact_support
    {v : X} {u g : X → ℝ} (h : HasWeakDirectionalDerivative μ v u g)
    {K : Set X} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hg : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    {φ : X → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hgφ : Integrable (fun x ↦ (g x : ℂ) * φ x) μ)
    (huφ : Integrable (fun x ↦ (u x : ℂ) * fderiv ℝ φ x v) μ) :
    (∫ x, (g x : ℂ) * φ x ∂μ) = -(∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ) := by
  have hφd (x : X) : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have hreD (x : X) : fderiv ℝ (fun x ↦ (φ x).re) x v = (fderiv ℝ φ x v).re := by
    exact congrArg (fun L : X →L[ℝ] ℝ ↦ L v)
      ((Complex.reCLM.hasFDerivAt.comp x (hφd x)).fderiv)
  have himD (x : X) : fderiv ℝ (fun x ↦ (φ x).im) x v = (fderiv ℝ φ x v).im := by
    exact congrArg (fun L : X →L[ℝ] ℝ ↦ L v)
      ((Complex.imCLM.hasFDerivAt.comp x (hφd x)).fderiv)
  have hre := h.test_of_compact_support hK hu hg (Complex.reCLM.contDiff.comp hφ)
  have him := h.test_of_compact_support hK hu hg (Complex.imCLM.contDiff.comp hφ)
  apply Complex.ext
  · rw [Complex.neg_re]
    change Complex.reCLM (∫ x, (g x : ℂ) * φ x ∂μ) =
      -Complex.reCLM (∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hgφ, ← Complex.reCLM.integral_comp_comm huφ]
    simpa [Function.comp_def, hreD, mul_comm] using hre
  · rw [Complex.neg_im]
    change Complex.imCLM (∫ x, (g x : ℂ) * φ x ∂μ) =
      -Complex.imCLM (∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hgφ, ← Complex.imCLM.integral_comp_comm huφ]
    simpa [Function.comp_def, himD, mul_comm] using him

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_WeakFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

open OAI.Analysis.Fourier.Wave

open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

theorem contDiff_fourierKernel {d : ℕ} (ξ : Space d) :
    ContDiff ℝ 1 (fourierKernel ξ) := by
  unfold fourierKernel
  simp only [Real.fourierChar_apply]
  change ContDiff ℝ 1 (fun x : Space d ↦
    Complex.exp (Complex.ofRealCLM (2 * Real.pi * -(inner ℝ x ξ)) * Complex.I))
  have hi : ContDiff ℝ 1 (fun x : Space d ↦ inner ℝ x ξ) :=
    ((innerSL ℝ).flip ξ).contDiff
  have hr : ContDiff ℝ 1 (fun x : Space d ↦ 2 * Real.pi * -(inner ℝ x ξ)) :=
    contDiff_const.mul hi.neg
  have hz := Complex.ofRealCLM.contDiff.comp hr
  exact (hz.mul contDiff_const).cexp

theorem fderiv_fourierKernel {d : ℕ} (ξ x v : Space d) :
    fderiv ℝ (fourierKernel ξ) x v =
      (-2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * fourierKernel ξ x := by
  simpa only [fourierKernel] using!
    Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x v ξ

theorem fourier_eq_kernel {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    𝓕 f ξ = ∫ x, f x * fourierKernel ξ x := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, fourierKernel, mul_comm]

theorem integrable_mul_fourierKernel {d : ℕ} {f : Space d → ℂ}
    (hf : Integrable f) (ξ : Space d) :
    Integrable (fun x ↦ f x * fourierKernel ξ x) := by
  apply hf.norm.mono'
    (hf.aestronglyMeasurable.mul (contDiff_fourierKernel ξ).continuous.aestronglyMeasurable)
  exact Eventually.of_forall fun x ↦ by simp

/-- The exact Fourier multiplier identity for an actual weak derivative.
The input functions need not have classical derivatives or be continuous. -/
theorem realFourier_weakDerivative {d : ℕ} {v : Space d} {u g : Space d → ℝ}
    (h : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v u g)
    {K : Set (Space d)} (hK : IsCompact K)
    (huK : ∀ᵐ x, x ∉ K → u x = 0) (hgK : ∀ᵐ x, x ∉ K → g x = 0)
    (hu : Integrable u) (hg : Integrable g) (ξ : Space d) :
    realFourier g ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * realFourier u ξ := by
  let c : ℂ := 2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)
  have hd (x : Space d) : fderiv ℝ (fourierKernel ξ) x v = -c * fourierKernel ξ x := by
    rw [fderiv_fourierKernel]
    dsimp only [c]
    ring
  have hiu := integrable_mul_fourierKernel hu.ofReal ξ
  have hig := integrable_mul_fourierKernel hg.ofReal ξ
  have hid : Integrable (fun x ↦ (u x : ℂ) * fderiv ℝ (fourierKernel ξ) x v) := by
    simpa only [hd, mul_left_comm, mul_assoc] using! hiu.const_mul (-c)
  have he := h.complex_test_of_compact_support hK huK hgK (contDiff_fourierKernel ξ) hig hid
  change 𝓕 (fun x ↦ (g x : ℂ)) ξ = c * 𝓕 (fun x ↦ (u x : ℂ)) ξ
  rw [fourier_eq_kernel, fourier_eq_kernel]
  rw [he]
  simp_rw [hd]
  have hfun : (fun x ↦ (u x : ℂ) * (-c * fourierKernel ξ x)) =
      (fun x ↦ -c * ((u x : ℂ) * fourierKernel ξ x)) := by
    funext x
    ring
  rw [hfun, integral_const_mul]
  ring

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_WeakIterated
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

theorem norm_realFourier_le {d : ℕ} (u : Space d → ℝ) (ξ : Space d) :
    ‖realFourier u ξ‖ ≤ ∫ x, ‖u x‖ := by
  rw [realFourier, fourier_eq_kernel]
  calc
    ‖∫ x, (u x : ℂ) * fourierKernel ξ x‖ ≤
        ∫ x, ‖(u x : ℂ) * fourierKernel ξ x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ := by simp

/-- Iteration of the genuine weak Fourier derivative identity, using only
the finitely many derivatives that are actually provided. -/
theorem realFourier_iterated_weakDerivative {d k : ℕ} (v : Space d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v (U j) (U (j + 1)))
    (ξ : Space d) :
    realFourier (U k) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) ^ k * realFourier (U 0) ξ := by
  have hi (j : ℕ) : j ≤ k → realFourier (U j) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) ^ j * realFourier (U 0) ξ := by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjk : j < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      rw [realFourier_weakDerivative (hUD j hjk) hK (hUK j hjk.le) (hUK (j + 1) hj)
        (hUi j hjk.le) (hUi (j + 1) hj), ih hjk.le, pow_succ]
      ring
  exact hi k le_rfl

theorem norm_multiplier_iterated_weakDerivative {d k : ℕ} (v : Space d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v (U j) (U (j + 1)))
    (ξ : Space d) :
    (2 * Real.pi * |inner ℝ v ξ|) ^ k * ‖realFourier (U 0) ξ‖ ≤ ∫ x, ‖U k x‖ := by
  have he := congrArg norm (realFourier_iterated_weakDerivative v U hK hUK hUi hUD ξ)
  have he' : ‖realFourier (U k) ξ‖ =
      (2 * Real.pi * |inner ℝ v ξ|) ^ k * ‖realFourier (U 0) ξ‖ := by
    simpa only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] using he
  rw [← he']
  exact norm_realFourier_le (U k) ξ

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_CoordinateDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

/-- One coordinate detects the Euclidean norm, with a deliberately non-sharp
dimension factor. -/
theorem exists_large_coordinate {d : ℕ} (hd : 0 < d) (ξ : Space d) :
    ∃ i : Fin d, ‖ξ‖ ≤ (d : ℝ) * |ξ i| := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |ξ j|) hne
  refine ⟨i, ?_⟩
  have heq : (∑ j : Fin d, EuclideanSpace.single j (ξ j)) = ξ := by
    ext j
    simp
  calc
    ‖ξ‖ = ‖∑ j : Fin d, EuclideanSpace.single j (ξ j)‖ := congrArg norm heq.symm
    _ ≤ ∑ j : Fin d, ‖EuclideanSpace.single j (ξ j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |ξ j| := by simp
    _ ≤ ∑ _j : Fin d, |ξ i| := Finset.sum_le_sum fun j hj ↦ hmax j hj
    _ = (d : ℝ) * |ξ i| := by simp

/-- Genuine iterated derivatives in one coordinate give decay in that
coordinate. -/
theorem coordinate_fourier_decay {d k : ℕ} (i : Fin d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume
      (EuclideanSpace.single i 1) (U j) (U (j + 1)))
    (ξ : Space d) :
    |ξ i| ^ k * ‖realFourier (U 0) ξ‖ ≤ ∫ x, ‖U k x‖ := by
  have he := norm_multiplier_iterated_weakDerivative
    (EuclideanSpace.single i 1) U hK hUK hUi hUD ξ
  have hi : inner ℝ (EuclideanSpace.single i 1) ξ = ξ i := by
    simpa using! EuclideanSpace.inner_single_left i (1 : ℝ) ξ
  rw [hi] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [abs_nonneg (ξ i)]

/-- Combining coordinate decay with a uniform bound gives radial polynomial
decay. Only positivity of the dimension is needed. -/
theorem polynomial_decay_of_coordinate_bounds {d k : ℕ} (hd : 0 < d)
    (F : Space d → ℂ) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hbound : ∀ ξ, ‖F ξ‖ ≤ N)
    (hcoord : ∀ i : Fin d, ∀ ξ, |ξ i| ^ k * ‖F ξ‖ ≤ M) :
    ∀ ξ, (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) := by
  intro ξ
  have hradial : ‖ξ‖ ^ k * ‖F ξ‖ ≤ (d : ℝ) ^ k * M := by
    obtain ⟨i, hi⟩ := exists_large_coordinate hd ξ
    calc
      ‖ξ‖ ^ k * ‖F ξ‖ ≤ ((d : ℝ) * |ξ i|) ^ k * ‖F ξ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi k) (norm_nonneg _)
      _ = (d : ℝ) ^ k * (|ξ i| ^ k * ‖F ξ‖) := by rw [mul_pow]; ring
      _ ≤ (d : ℝ) ^ k * M := mul_le_mul_of_nonneg_left (hcoord i ξ) (by positivity)
  by_cases hsmall : ‖ξ‖ ≤ 1
  · calc
      (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ 2 ^ k * N := by
        apply mul_le_mul _ (hbound ξ) (norm_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hlarge : 1 ≤ ‖ξ‖ := (lt_of_not_ge hsmall).le
    calc
      (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ (2 * ‖ξ‖) ^ k * ‖F ξ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * (‖ξ‖ ^ k * ‖F ξ‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * ((d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left hradial (by positivity)
      _ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) (by positivity)

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_CompactEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

theorem integrable_of_memLp_two_compact_support {d : ℕ} {u : Space d → ℝ}
    (hu : MemLp u 2) {K : Set (Space d)} (hK : IsCompact K)
    (hs : ∀ᵐ x, x ∉ K → u x = 0) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hi : IntegrableOn u K := (hu.restrict K).integrable (by norm_num)
  have he : u =ᵐ[volume] K.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h, hx h]
  exact (hi.integrable_indicator hK.measurableSet).congr he.symm

/-- A compactly supported family of genuine L² weak derivatives of order
strictly above `dimension + q` has a real C^q representative. No continuity of
the original L² representative and no Fourier decay assumption is needed. -/
theorem exists_contDiff_representative_of_compact_derivative_family {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (U α) (U (i :: α))) :
    ∃ g : Space d → ℝ, ContDiff ℝ q g ∧ U [] =ᵐ[volume] g := by
  have hUi (α : List (Fin d)) (hα : α.length ≤ k) : Integrable (U α) :=
    integrable_of_memLp_two_compact_support (hU2 α hα) hK (hUK α hα)
  let N : ℝ := ∫ x, ‖U [] x‖
  let M : ℝ := ∑ i : Fin d, ∫ x, ‖U (List.replicate k i) x‖
  have hN : 0 ≤ N := integral_nonneg fun _ ↦ norm_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hcoord (i : Fin d) (ξ : Space d) :
      |ξ i| ^ k * ‖realFourier (U []) ξ‖ ≤ M := by
    have h := coordinate_fourier_decay i (fun j ↦ U (List.replicate j i)) hK
      (fun j hj ↦ hUK _ (by simpa using hj))
      (fun j hj ↦ hUi _ (by simpa using hj))
      (fun j hj ↦ by
        simpa only [List.replicate_succ] using
          hUD (List.replicate j i) (by simpa using hj) i) ξ
    simp only [List.replicate_zero] at h
    refine h.trans ?_
    exact Finset.single_le_sum
      (f := fun j : Fin d ↦ ∫ x : Space d, ‖U (List.replicate k j) x‖)
      (fun j _ ↦ integral_nonneg fun x ↦ norm_nonneg _)
      (Finset.mem_univ i)
  have hpoly := polynomial_decay_of_coordinate_bounds hd (realFourier (U [])) hN hM
    (norm_realFourier_le (U [])) hcoord
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_representative_of_polynomial_fourier_decay
    (hUi [] (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).ofReal (hU2 [] (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).ofReal
    (show 0 ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) by positivity) hk hpoly
  refine ⟨fun x ↦ (g x).re, Complex.reCLM.contDiff.comp hg, ?_⟩
  filter_upwards [hgeq] with x hx
  simpa using congrArg Complex.re hx

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Green

theorem contDiff_halfspaceGapCutoff (n : ℕ) : ContDiff ℝ ∞ (halfspaceGapCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem hasDerivAt_halfspaceGapCutoff (n : ℕ) (t : ℝ) :
    HasDerivAt (halfspaceGapCutoff n) (halfspaceGapSlope n t) t := by
  have h := (((Real.smoothTransition.contDiff (n:=1)).differentiable one_ne_zero
    (((n:ℝ)+1)*t-1)).hasDerivAt).comp t
      (((hasDerivAt_id t).const_mul ((n:ℝ)+1)).sub_const 1)
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | ((try funext x) <;> simp [halfspaceGapCutoff,halfspaceGapSlope,mul_comm])

theorem halfspaceGapCutoff_nonneg (n : ℕ) (t : ℝ) : 0≤halfspaceGapCutoff n t :=
  Real.smoothTransition.nonneg _

theorem halfspaceGapCutoff_le_one (n : ℕ) (t : ℝ) : halfspaceGapCutoff n t≤1 :=
  Real.smoothTransition.le_one _

theorem halfspaceGapCutoff_zero {n : ℕ} {t : ℝ} (ht : ((n:ℝ)+1)*t≤1) :
    halfspaceGapCutoff n t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eventually_gap_argument_gt_one {t : ℝ} (ht : 0<t) :
    ∀ᶠ n:ℕ in atTop, 1<((n:ℝ)+1)*t-1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/t)
  have hNt : 2<(N:ℝ)*t := (div_lt_iff₀ ht).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  nlinarith

theorem halfspaceGapCutoff_tendsto (t : ℝ) :
    Tendsto (fun n ↦ halfspaceGapCutoff n t) atTop (𝓝 (if 0<t then (1:ℝ) else 0)) := by
  split_ifs with ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gap_argument_gt_one ht] with n hn
    exact (Real.smoothTransition.one_of_one_le hn.le).symm
  · have hz n : halfspaceGapCutoff n t=0 := halfspaceGapCutoff_zero (by
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(n:ℝ)+1) (le_of_not_gt ht)
      linarith)
    simp only [hz]
    exact tendsto_const_nhds

theorem halfspaceGapSlope_eventually_zero (t : ℝ) :
    ∀ᶠ n:ℕ in atTop, halfspaceGapSlope n t=0 := by
  by_cases ht : 0<t
  · filter_upwards [eventually_gap_argument_gt_one ht] with n hn
    simp [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_right hn]
  · apply Eventually.of_forall
    intro n
    have hn : ((n:ℝ)+1)*t-1<0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(n:ℝ)+1) (le_of_not_gt ht)
      linarith
    simp [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_left hn]

theorem exists_transition_derivative_bound :
    ∃ D:ℝ,0≤D ∧ ∀t,|deriv Real.smoothTransition t|≤D := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl
  obtain ⟨D,hD⟩ := (isCompact_Icc.image hd).isBounded.exists_norm_le
  have hD0 : 0≤D := (norm_nonneg _).trans (hD _ (mem_image_of_mem _ (show (0:ℝ)∈Icc 0 1 by norm_num)))
  refine ⟨D,hD0,fun t ↦ ?_⟩
  by_cases ht : t∈Icc (0:ℝ) 1
  · exact hD _ (mem_image_of_mem _ ht)
  · rcases not_and_or.mp ht with hl|hr
    · rw [OAI.Analysis.PDE.Green.transition_deriv_zero_left (lt_of_not_ge hl),abs_zero]
      exact hD0
    · rw [OAI.Analysis.PDE.Green.transition_deriv_zero_right (lt_of_not_ge hr),abs_zero]
      exact hD0

theorem halfspaceGapSlope_mul_bound {D L : ℝ} (hD : 0≤D) (hL : 0≤L)
    (hder : ∀t,|deriv Real.smoothTransition t|≤D)
    (n : ℕ) (t z : ℝ) (hz : |z|≤L*|t|) :
    |halfspaceGapSlope n t*z|≤2*D*L := by
  have hn : 0<(n:ℝ)+1 := by positivity
  by_cases ht : ((n:ℝ)+1)*t-1∈Icc (0:ℝ) 1
  · have ht0 : 0<t := by nlinarith [ht.1]
    have ht2 : ((n:ℝ)+1)*t≤2 := by linarith [ht.2]
    rw [halfspaceGapSlope,abs_mul,abs_mul,abs_of_pos hn]
    calc
      _ ≤ ((n:ℝ)+1)*D*(L*|t|) := by gcongr; exact hder _
      _ = (((n:ℝ)+1)*t)*(D*L) := by rw [abs_of_pos ht0]; ring
      _ ≤ 2*(D*L) := mul_le_mul_of_nonneg_right ht2 (mul_nonneg hD hL)
      _ = _ := by ring
  · rcases not_and_or.mp ht with hl|hr
    · simp only [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_left (lt_of_not_ge hl),mul_zero,zero_mul,abs_zero]
      positivity
    · simp only [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_right (lt_of_not_ge hr),mul_zero,zero_mul,abs_zero]
      positivity

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_SobolevWeakTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak

variable {X Y V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weak derivatives commute with a measure-preserving linear change of
coordinates, including a change between the finite Pi and Euclidean norms. -/
theorem HasWeakDirectionalDerivative.comp_measurePreserving_equiv
    {μ : Measure X} {ν : Measure Y} (e : X ≃L[ℝ] Y)
    (he : MeasurePreserving e μ ν) {v : X} {u g : Y → V}
    (h : HasWeakDirectionalDerivative ν (e v) u g) :
    HasWeakDirectionalDerivative μ v (u ∘ e) (g ∘ e) := by
  intro φ hφ hφs
  let ψ : Y → V := φ ∘ e.symm
  have hψ : ContDiff ℝ 1 ψ := hφ.comp e.symm.contDiff
  have hψs : HasCompactSupport ψ := hφs.comp_homeomorph e.symm.toHomeomorph
  have hd (y : Y) : fderiv ℝ ψ y (e v) = fderiv ℝ φ (e.symm y) v := by
    have hder := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp y
      e.symm.toContinuousLinearMap.hasFDerivAt
    have hder' : HasFDerivAt ψ
        ((fderiv ℝ φ (e.symm y)).comp e.symm.toContinuousLinearMap) y := hder
    rw [hder'.fderiv]
    simp
  have htest := h ψ hψ hψs
  have hleft := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ inner ℝ (g y) (ψ y))
  have hright := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ inner ℝ (u y) (fderiv ℝ ψ y (e v)))
  rw [← hleft, ← hright] at htest
  simpa only [hd, ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using htest

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_PiEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

/-- The compact-support Sobolev embedding in the raw finite Pi coordinates
used by the weak elliptic equation. -/
theorem exists_contDiff_pi_representative_of_compact_derivative_family {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧ U [] =ᵐ[volume] g := by
  let e : Space d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have he : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin d)
  have hei : MeasurePreserving e.symm := PiLp.volume_preserving_toLp (Fin d)
  let V : List (Fin d) → Space d → ℝ := fun α ↦ U α ∘ e
  have hVK (α : List (Fin d)) (hα : α.length ≤ k) :
      ∀ᵐ x, x ∉ e.symm '' K → V α x = 0 := by
    filter_upwards [he.quasiMeasurePreserving.ae (hUK α hα)] with x hx
    intro hnot
    apply hx
    intro hmem
    exact hnot ⟨e x, hmem, e.symm_apply_apply x⟩
  have hVD (α : List (Fin d)) (hα : α.length < k) (i : Fin d) :
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (V α) (V (i :: α)) := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative.comp_measurePreserving_equiv e he
    have hs : e (EuclideanSpace.single i 1) = Pi.single i 1 := by
      rfl
    rw [hs]
    exact hUD α hα i
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_representative_of_compact_derivative_family hd hk V
    (hK.image e.symm.continuous) hVK (fun α hα ↦ (hU2 α hα).comp_measurePreserving he) hVD
  refine ⟨g ∘ e.symm, hg.comp e.symm.contDiff, ?_⟩
  have h := hei.quasiMeasurePreserving.ae hgeq
  filter_upwards [h] with x hx
  simpa only [V, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx

theorem exists_contDiff_pi_representative_of_compact_L2_derivatives {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧ (U [] : (Fin d → ℝ) → ℝ) =ᵐ[volume] g := by
  exact exists_contDiff_pi_representative_of_compact_derivative_family hd hk
    (fun α ↦ U α) hK hUK (fun α _ ↦ Lp.memLp (U α)) hUD

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Coefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Polynomial
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

theorem reflectionNode_negative {N : ℕ} (j : Fin N) : reflectionNode j<0 := by
  dsimp [reflectionNode]
  linarith [Nat.cast_nonneg (α:=ℝ) j.val]

theorem reflectionNode_injective (N : ℕ) : Function.Injective (@reflectionNode N) := by
  intro i j hij
  apply Fin.ext
  dsimp [reflectionNode] at hij
  have hc : (i.val:ℝ)=j.val := by linarith
  exact_mod_cast hc

/-- The finite reflection weights match every normal derivative below
the prescribed order. They are actual Lagrange interpolation weights. -/
theorem reflectionCoefficient_moment {N r : ℕ} (hr : r<N) :
    ∑ j : Fin N, reflectionCoefficient N j * reflectionNode j ^ r = 1 := by
  have hinj : Set.InjOn (@reflectionNode N) (Finset.univ : Finset (Fin N)) :=
    (reflectionNode_injective N).injOn
  have hdeg : ((X : ℝ[X])^r).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Polynomial.degree_X_pow]
    simpa using hr
  have he := congrArg (Polynomial.eval (1:ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Polynomial.eval_pow,Polynomial.eval_X,one_pow,Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectionCoefficient]
  ring

end OAI.Analysis.Normed.Function.Sobolev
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

theorem smoothH1Pair_mem_H1Zero {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (hΩ : tsupport u ⊆ Ω) : smoothH1Pair u hu hs ∈ H1Zero Ω :=
  subset_closure ⟨u, hu, hs, hΩ, rfl⟩

theorem smoothH1Pair_difference_bound (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (j : Fin (m + 1))
    {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h (smoothH1Pair u hu hs).1‖ ≤
      ‖(smoothH1Pair u hu hs).2‖ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdc : Continuous du := OAI.Analysis.PDE.Green.continuous_directional hu1 (Pi.single j 1)
  have hds : HasCompactSupport du := hs.fderiv_apply (𝕜 := ℝ) _
  have hd : MemLp du 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hg : MemLp (OAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
    (OAI.Analysis.PDE.Variational.continuous_cellGradient hu1).memLp_of_hasCompactSupport (hasCompactSupport_cellGradient hs)
  refine (norm_differenceQuotientL2_smooth_le volume hu1
    (hu.continuous.memLp_of_hasCompactSupport hs) (Pi.single j 1) hh hd).trans ?_
  change ‖hd.toLp du‖ ≤ ‖hg.toLp (OAI.Analysis.PDE.Variational.cellGradient u)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral, OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (OAI.Analysis.PDE.Variational.cellGradient u x) j) 2

/-- Uniform difference-quotient control survives the actual strong graph
completion. This is not an assumed weak differentiability estimate. -/
theorem H1Zero.difference_bound {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h p.1‖ ≤ ‖p.2‖ := by
  have hc : IsClosed {q : H1Pair m |
      ‖differenceQuotientL2 volume (Pi.single j 1) h q.1‖ ≤ ‖q.2‖} :=
    isClosed_le (((differenceQuotientL2 volume (Pi.single j 1) h).continuous.comp
      continuous_fst).norm) continuous_snd.norm
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, _, rfl⟩
  exact smoothH1Pair_difference_bound u hu hs j hh

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_L2Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

theorem coefficientLpCLM_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLpCLM A hA hM hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  coefficientLp_ae A hA hAM f

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Multiplier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rectangular bounded coefficient fields on the actual L² spaces. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

theorem fieldMultiplierCLM_ae (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    fieldMultiplierCLM A hA hM u =ᵐ[μ] fun x ↦ A x (u x) :=
  fieldMultiplier_ae A hA hM u

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure X}

theorem cutoffL2_ae (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u : Lp V 2 μ) :
    cutoffL2 η hη hM u =ᵐ[μ] fun x ↦ η x • u x := by
  exact fieldMultiplierCLM_ae _ _ _ _

theorem vectorProductL2_ae (g : X → V) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    vectorProductL2 g hg hM u =ᵐ[μ] fun x ↦ u x • g x := by
  exact fieldMultiplierCLM_ae _ _ _ _

variable {m : ℕ}

theorem cutoffH1Pair_value_ae (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK p).1 =ᵐ[volume] fun x ↦ η x * p.1 x :=
  cutoffL2_ae η hη.continuous hM p.1

theorem cutoffH1Pair_gradient_ae (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK p).2 =ᵐ[volume]
      fun x ↦ η x • p.2 x + p.1 x • OAI.Analysis.PDE.Variational.cellGradient η x := by
  change cutoffL2 η hη.continuous hM p.2 +
    vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1 =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (cutoffL2 η hη.continuous hM p.2)
      (vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1),
    cutoffL2_ae η hη.continuous hM p.2,
    vectorProductL2_ae (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1] with x hx hy hz
  rw [hx]
  simp only [Pi.add_apply, hy, hz]

theorem cellGradient_mul {η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ η y * u y) x =
      η x • OAI.Analysis.PDE.Variational.cellGradient u x + u x • OAI.Analysis.PDE.Variational.cellGradient η x := by
  ext i
  change fderiv ℝ (η * u) x (Pi.single i 1) = _
  rw [((hη x).hasFDerivAt.mul (hu x).hasFDerivAt).fderiv]
  simp

theorem cutoffH1Pair_smooth (η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) :
    cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (smoothH1Pair u hu hs) =
      smoothH1Pair (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [cutoffH1Pair_value_ae η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (smoothH1Pair u hu hs),
      smoothH1Pair_value_ae u hu hs,
      smoothH1Pair_value_ae (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left] with x hx hy hz
    rw [hx, hy, hz]
  · apply Lp.ext
    filter_upwards [cutoffH1Pair_gradient_ae η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (smoothH1Pair u hu hs),
      smoothH1Pair_value_ae u hu hs, smoothH1Pair_gradient_ae u hu hs,
      smoothH1Pair_gradient_ae (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left]
      with x hx hy hz hw
    rw [hx, hy, hz, hw, cellGradient_mul (hη.differentiable (by simp)) (hu.differentiable (by simp))]

/-- Smooth bounded cutoffs act on the genuine H¹ graph closure and localize
the admissible support of weak tests. -/
theorem H1Zero.cutoff {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hsupport : tsupport η ∩ Ω ⊆ Ω') :
    cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m |
      cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [cutoffH1Pair_smooth η u hη hu hs hM hK]
  apply smoothH1Pair_mem_H1Zero
  intro x hx
  exact hsupport ⟨tsupport_mul_subset_left hx, hΩ (tsupport_mul_subset_right hx)⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Energy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The concrete cutoff energy and the coefficient commutator. -/

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weightedYoung {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    2 * a * b ≤ lam * a ^ 2 + lam⁻¹ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ hlam).mp
  have hi : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
  nlinarith [sq_nonneg (lam * a - b)]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}

omit [NormedSpace ℝ X] in
theorem norm_cutoffL2_le (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u : Lp E 2 μ) :
    ‖cutoffL2 η hη hM u‖ ≤ M * ‖u‖ :=
  norm_fieldMultiplier_le (scalarField η) (continuous_scalarField hη).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_scalarField_le η x).trans (hM x)) u

omit [NormedSpace ℝ X] in
theorem norm_vectorProductL2_le (g : X → E) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    ‖vectorProductL2 g hg hM u‖ ≤ M * ‖u‖ :=
  norm_fieldMultiplier_le (vectorField g) (continuous_vectorField hg).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_vectorField_le g x).trans (hM x)) u

omit [NormedSpace ℝ X] in
theorem inner_cutoffL2 (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u w : Lp E 2 μ) :
    inner ℝ u (cutoffL2 η hη hM w) = inner ℝ (cutoffL2 η hη hM u) w := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae η hη hM u, cutoffL2_ae η hη hM w] with x hx hy
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
theorem fieldMultiplier_lower_bound (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ}
    (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M)
    (hell : ∀ᵐ x ∂μ, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) (u : Lp E 2 μ) :
    lam * ‖u‖ ^ 2 ≤ inner ℝ (fieldMultiplierCLM A hA hM u) u := by
  calc
    _ = ∫ x, lam * inner ℝ (u x) (u x) ∂μ := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, inner ℝ (fieldMultiplierCLM A hA hM u x) (u x) ∂μ := by
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul lam)
        (L2.integrable_inner (𝕜 := ℝ) _ _)
      filter_upwards [fieldMultiplierCLM_ae A hA hM u, hell] with x hx he
      rw [hx, real_inner_self_eq_norm_sq]
      exact he _
    _ = _ := (L2.inner_def _ _).symm

omit [NormedSpace ℝ X] in
theorem cutoffL2_fieldMultiplier (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B)
    (u : Lp E 2 μ) :
    cutoffL2 η hη hM (fieldMultiplierCLM A hA hB u) =
      fieldMultiplierCLM A hA hB (cutoffL2 η hη hM u) := by
  apply Lp.ext
  filter_upwards [cutoffL2_ae η hη hM (fieldMultiplierCLM A hA hB u),
    fieldMultiplierCLM_ae A hA hB u,
    fieldMultiplierCLM_ae A hA hB (cutoffL2 η hη hM u), cutoffL2_ae η hη hM u]
    with x hx hy hz hw
  rw [hx, hy, hz, hw, map_smul]

variable [μ.IsAddRightInvariant]

/-- Exact product rule on the genuine L² coefficient multiplier. -/
theorem differenceQuotientL2_fieldMultiplier (v : X) (h : ℝ)
    (A : X → E →L[ℝ] E) (hA : Continuous A) {M D : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) (hD : ∀ x, ‖differenceQuotient v h A x‖ ≤ D)
    (u : Lp E 2 μ) :
    differenceQuotientL2 μ v h
        (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hM) u) =
      fieldMultiplierCLM (fun x ↦ A (x + h • v))
        (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hM _) (differenceQuotientL2 μ v h u) +
      fieldMultiplierCLM (differenceQuotient v h A)
        (continuous_differenceQuotient v h hA).aestronglyMeasurable
        (Eventually.of_forall hD) u := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (fieldMultiplierCLM_ae A hA.aestronglyMeasurable (Eventually.of_forall hM) u)
  filter_upwards [coe_differenceQuotientL2 μ v h
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hM) u),
    fieldMultiplierCLM_ae A hA.aestronglyMeasurable (Eventually.of_forall hM) u, ht,
    Lp.coeFn_add
      (fieldMultiplierCLM (fun x ↦ A (x + h • v))
        (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hM _) (differenceQuotientL2 μ v h u))
      (fieldMultiplierCLM (differenceQuotient v h A)
        (continuous_differenceQuotient v h hA).aestronglyMeasurable
        (Eventually.of_forall hD) u),
    fieldMultiplierCLM_ae (fun x ↦ A (x + h • v))
      (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM _) (differenceQuotientL2 μ v h u),
    fieldMultiplierCLM_ae (differenceQuotient v h A)
      (continuous_differenceQuotient v h hA).aestronglyMeasurable
      (Eventually.of_forall hD) u,
    coe_differenceQuotientL2 μ v h u] with x hx hy hz hw hp hq hr
  rw [hx, hw]
  simp only [Pi.add_apply, hp, hq, hr, differenceQuotient, hy, hz,
    map_smul, map_sub, smul_apply, sub_apply]
  module

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Localization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]

/-- The product rule with the cutoff on the unshifted difference quotient.
This form avoids any extra enlargement of the energy cutoff. -/
theorem differenceQuotientL2_cutoff (η : X → ℝ) (hη : Continuous η) {M L : ℝ}
    (hM : ∀ x, |η x| ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, |differenceQuotient v h η x| ≤ L) (u : Lp E 2 μ) :
    differenceQuotientL2 μ v h (cutoffL2 η hη hM u) =
      cutoffL2 η hη hM (differenceQuotientL2 μ v h u) +
        cutoffL2 (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
          hL (translateL2 μ (h • v) u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (cutoffL2_ae η hη hM u)
  filter_upwards [coe_differenceQuotientL2 μ v h (cutoffL2 η hη hM u),
    cutoffL2_ae η hη hM u, ht,
    Lp.coeFn_add (cutoffL2 η hη hM (differenceQuotientL2 μ v h u))
      (cutoffL2 (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
        hL (translateL2 μ (h • v) u)),
    cutoffL2_ae η hη hM (differenceQuotientL2 μ v h u),
    cutoffL2_ae (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
      hL (translateL2 μ (h • v) u), coe_differenceQuotientL2 μ v h u,
    coe_translateL2 μ (h • v) u] with x hx hy hz hw ha hb hc hd
  rw [hx, hw]
  simp only [Pi.add_apply, ha, hb, hc, hd, differenceQuotient, hy, hz,
    smul_eq_mul]
  module

theorem norm_differenceQuotientL2_cutoff_le (η : X → ℝ) (hη : Continuous η) {M L : ℝ}
    (hM : ∀ x, |η x| ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, |differenceQuotient v h η x| ≤ L) (u : Lp E 2 μ) :
    ‖differenceQuotientL2 μ v h (cutoffL2 η hη hM u)‖ ≤
      ‖cutoffL2 η hη hM (differenceQuotientL2 μ v h u)‖ + L * ‖u‖ := by
  rw [differenceQuotientL2_cutoff μ η hη hM v h hL u]
  have hb := norm_cutoffL2_le (differenceQuotient v h η)
    (continuous_differenceQuotient v h hη) hL (translateL2 μ (h • v) u)
  rw [norm_translateL2] at hb
  exact (norm_add_le _ _).trans (add_le_add le_rfl hb)

variable [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ X] [μ.IsAddRightInvariant] in
theorem integrable_cutoffL2 (η : X → ℝ) (hη : Continuous η)
    (hs : HasCompactSupport η) {M : ℝ} (hM : ∀ x, |η x| ≤ M) (u : Lp E 2 μ) :
    Integrable (cutoffL2 η hη hM u : X → E) μ := by
  have hu : IntegrableOn (cutoffL2 η hη hM u : X → E) (tsupport η) μ := by
    have : IsFiniteMeasure (μ.restrict (tsupport η)) :=
      ⟨by simpa using hs.isCompact.measure_lt_top (μ := μ)⟩
    exact ((Lp.memLp (cutoffL2 η hη hM u)).restrict (tsupport η)).integrable (by norm_num)
  have he : (cutoffL2 η hη hM u : X → E) =ᵐ[μ]
      (tsupport η).indicator (cutoffL2 η hη hM u : X → E) := by
    filter_upwards [cutoffL2_ae η hη hM u] with x hx
    by_cases hxs : x ∈ tsupport η
    · simp [hxs]
    · rw [indicator_of_notMem hxs, hx, image_eq_zero_of_notMem_tsupport hxs, zero_smul]
  exact (hu.integrable_indicator isClosed_closure.measurableSet).congr he.symm

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_LocalDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)

omit [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.congr_on
    {Ω : Set X} {v : X} {u g u' g' : X → E}
    (hg : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hu : ∀ᵐ x ∂μ, x ∈ Ω → u x = u' x)
    (hh : ∀ᵐ x ∂μ, x ∈ Ω → g x = g' x) :
    HasWeakDirectionalDerivativeOn μ Ω v u' g' := by
  intro φ hφ hs hsub
  have hl : (∫ x, inner ℝ (g x) (φ x) ∂μ) = ∫ x, inner ℝ (g' x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hr : (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) =
      ∫ x, inner ℝ (u' x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hd : fderiv ℝ φ x = 0 := by
        by_contra hd
        exact hxs ((support_fderiv_subset ℝ) hd)
      simp [hd]
  rw [← hl, ← hr]
  exact hg φ hφ hs hsub

omit [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.mono {Ω Ω' : Set X} {v : X} {u g : X → E}
    (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) (hsub : Ω' ⊆ Ω) :
    HasWeakDirectionalDerivativeOn μ Ω' v u g :=
  fun φ hφ hs hφsub ↦ hg φ hφ hs (hφsub.trans hsub)

variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivative.on
    {Ω : Set X} {v : X} {u g : X → E}
    (hg : HasWeakDirectionalDerivative μ v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v u g :=
  fun φ hφ hs _ ↦ hg φ hφ hs

omit [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
/-- A derivative of the localized field is the actual local derivative
on every region where its cutoff is one. -/
theorem HasWeakDirectionalDerivative.cutoff_eq_one
    {Ω : Set X} {η : X → ℝ} (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hone : ∀ x ∈ Ω, η x = 1)
    {v : X} {u : Lp E 2 μ} {g : X → E}
    (hg : HasWeakDirectionalDerivative μ v (cutoffL2 η hη hM u) g) :
    HasWeakDirectionalDerivativeOn μ Ω v u g := by
  intro φ hφ hs hsub
  rw [hg φ hφ hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae η hη hM u] with x hx
  by_cases hxs : x ∈ tsupport φ
  · rw [hx, hone x (hsub hxs), one_smul]
  · have hd : fderiv ℝ φ x = 0 := by
      by_contra hd
      exact hxs ((support_fderiv_subset ℝ) hd)
    simp [hd]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceTestGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

theorem contDiff_halfspaceTest (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (halfspaceTest n k φ) :=
  (((contDiff_halfspaceGapCutoff n).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp (contDiff_apply ℝ ℝ k)).mul hφ

theorem halfspaceTest_support (n : ℕ) (k : Fin d) (φ : (Fin d→ℝ)→ℝ) :
    tsupport (halfspaceTest n k φ)⊆{x|0<x k} := by
  have hs : tsupport (halfspaceTest n k φ)⊆{x | 1≤((n:ℝ)+1)*x k} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul (continuous_apply k)))
    intro x hx
    by_contra hnot
    apply hx
    change halfspaceGapCutoff n (x k)*φ x=0
    rw [halfspaceGapCutoff_zero (le_of_not_ge hnot),zero_mul]
  intro x hx
  have h := hs hx
  have hn : 0<(n:ℝ)+1 := by positivity
  change 1≤((n:ℝ)+1)*x k at h
  change 0<x k
  nlinarith

theorem hasCompactSupport_halfspaceTest (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hs : HasCompactSupport φ) : HasCompactSupport (halfspaceTest n k φ) := hs.mul_left

theorem halfspaceTest_derivative (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hφ : ContDiff ℝ 1 φ) (x v : Fin d→ℝ) :
    fderiv ℝ (halfspaceTest n k φ) x v =
      halfspaceGapCutoff n (x k)*fderiv ℝ φ x v + halfspaceGapSlope n (x k)*v k*φ x := by
  have hc := (hasDerivAt_halfspaceGapCutoff n (x k)).comp_hasFDerivAt x
    (ContinuousLinearMap.proj k : (Fin d→ℝ)→L[ℝ] ℝ).hasFDerivAt
  have h := (hc.mul (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have he := congrArg (fun L : (Fin d→ℝ)→L[ℝ] ℝ ↦ L v) h
  change fderiv ℝ (halfspaceTest n k φ) x v = _ at he
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Function.comp_apply] at he
  rw [he]
  ring

/-- A C¹ test vanishing on the coordinate hyperplane is linearly small
in the distance to that hyperplane. -/
theorem abs_test_le_normal {φ : (Fin d→ℝ)→ℝ} (hφ : ContDiff ℝ 1 φ)
    (k : Fin d) (hzero : ∀x,x k=0→φ x=0) {L : ℝ} (hL : ∀x,‖fderiv ℝ φ x‖≤L)
    (x : Fin d→ℝ) : |φ x|≤L*|x k| := by
  let y := Function.update x k 0
  have hy : φ y=0 := hzero y (by simp [y])
  have he : x-y=x k • Pi.single k (1:ℝ) := by
    ext j
    by_cases hj : j=k
    · subst j
      simp [y]
    · simp [y,hj]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z∈(univ : Set (Fin d→ℝ))) ↦ hφ.differentiable one_ne_zero z)
    (fun z _ ↦ hL z) (convex_univ : Convex ℝ (univ : Set (Fin d→ℝ)))
    (mem_univ y) (mem_univ x)
  rw [hy,sub_zero,he,norm_smul] at h
  simpa only [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] using h

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d : ℕ}

/-- Local weak differentiation in a halfspace may be tested up to its
boundary when the test vanishes there, or in a tangential direction.
The proof cuts out a shrinking boundary strip and controls the actual
commutator, rather than postulating a boundary trace. -/
theorem halfspace_weak_test
    (k : Fin d) (v : Fin d→ℝ) {u g : (Fin d→ℝ)→ℝ}
    (hu : Integrable u) (hg : Integrable g)
    (hd : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x|0<x k} v u g)
    (φ : (Fin d→ℝ)→ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hboundary : v k=0 ∨ ∀x,x k=0→φ x=0) :
    (∫ x in {x|0<x k},g x*φ x) = -(∫ x in {x|0<x k},u x*fderiv ℝ φ x v) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨D,hD⟩ := (hs.fderiv (𝕜:=ℝ)).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  have hD0 : 0≤D := (norm_nonneg _).trans (hD 0)
  obtain ⟨C,hC0,hC⟩ := exists_transition_derivative_bound
  have hnormal : ∃L:ℝ,0≤L ∧ ∀x,|v k*φ x|≤L*|x k| := by
    rcases hboundary with hv|hz
    · exact ⟨0,le_rfl,fun x ↦ by simp [hv]⟩
    · refine ⟨|v k| *D,mul_nonneg (abs_nonneg _) hD0,fun x ↦ ?_⟩
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_test_le_normal hφ k hz hD x) (abs_nonneg _)
  obtain ⟨L,hL0,hL⟩ := hnormal
  have htest (n : ℕ) : (∫ x,g x*halfspaceTest n k φ x) =
      -(∫ x,u x*fderiv ℝ (halfspaceTest n k φ) x v) := by
    simpa only [RCLike.inner_apply,conj_trivial,mul_comm] using
      hd (halfspaceTest n k φ) (contDiff_halfspaceTest n k hφ)
        (hasCompactSupport_halfspaceTest n k hs) (halfspaceTest_support n k φ)
  have hnormtest (n : ℕ) (x : Fin d→ℝ) : |halfspaceTest n k φ x|≤B := by
    rw [halfspaceTest,abs_mul,abs_of_nonneg (halfspaceGapCutoff_nonneg n (x k))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (halfspaceGapCutoff_le_one n (x k))).trans (hB x)
  have hnormder (n : ℕ) (x : Fin d→ℝ) :
      |fderiv ℝ (halfspaceTest n k φ) x v|≤D*‖v‖+2*C*L := by
    rw [halfspaceTest_derivative n k hφ]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (halfspaceGapCutoff_nonneg n (x k))]
      apply (mul_le_of_le_one_left (abs_nonneg _) (halfspaceGapCutoff_le_one n (x k))).trans
      exact ((fderiv ℝ φ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
    · rw [mul_assoc]
      exact halfspaceGapSlope_mul_bound hC0 hL0 hC n (x k) (v k*φ x) (hL x)
  let H : Set (Fin d→ℝ) := {x|0<x k}
  have hHm : MeasurableSet H := measurableSet_lt measurable_const (measurable_pi_apply k)
  have hvlim (x : Fin d→ℝ) : Tendsto (fun n ↦ halfspaceTest n k φ x) atTop (𝓝 (H.indicator φ x)) := by
    have h := (halfspaceGapCutoff_tendsto (x k)).mul_const (φ x)
    simpa only [halfspaceTest,H,indicator,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h
  have hdlim (x : Fin d→ℝ) : Tendsto (fun n ↦ fderiv ℝ (halfspaceTest n k φ) x v) atTop
      (𝓝 (H.indicator (fun y ↦ fderiv ℝ φ y v) x)) := by
    have heq : (fun n ↦ fderiv ℝ (halfspaceTest n k φ) x v) =ᶠ[atTop]
        (fun n ↦ halfspaceGapCutoff n (x k)*fderiv ℝ φ x v) := by
      filter_upwards [halfspaceGapSlope_eventually_zero (x k)] with n hn
      simp [halfspaceTest_derivative n k hφ,hn]
    apply Tendsto.congr' heq.symm
    have h := (halfspaceGapCutoff_tendsto (x k)).mul_const (fderiv ℝ φ x v)
    simpa only [H,indicator,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h
  have hleft : Tendsto (fun n ↦ ∫ x,g x*halfspaceTest n k φ x) atTop
      (𝓝 (∫ x in H,g x*φ x)) := by
    rw [← integral_indicator hHm]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖*B)
    · intro n
      exact hg.aestronglyMeasurable.mul (contDiff_halfspaceTest n k hφ).continuous.aestronglyMeasurable
    · exact hg.norm.mul_const B
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormtest n x) (norm_nonneg _)
    · filter_upwards with x
      have h := (hvlim x).const_mul (g x)
      by_cases hx : x∈H <;> simpa [indicator,hx] using h
  have hright : Tendsto (fun n ↦ ∫ x,u x*fderiv ℝ (halfspaceTest n k φ) x v) atTop
      (𝓝 (∫ x in H,u x*fderiv ℝ φ x v)) := by
    rw [← integral_indicator hHm]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖*(D*‖v‖+2*C*L))
    · intro n
      exact hu.aestronglyMeasurable.mul
        (((contDiff_halfspaceTest n k hφ).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable
    · exact hu.norm.mul_const _
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormder n x) (norm_nonneg _)
    · filter_upwards with x
      have h := (hdlim x).const_mul (u x)
      by_cases hx : x∈H <;> simpa [indicator,hx] using h
  exact tendsto_nhds_unique hleft (hright.neg.congr fun n ↦ (htest n).symm)

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Matrix
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

theorem normalScale_matrix (k : Fin d) (a : ℝ) :
    (normalScale k a : (Fin d→ℝ)→(Fin d→ℝ))=
      Matrix.toLin' (Matrix.diagonal (fun i : Fin d ↦ if i=k then a else 1)) := by
  funext x
  ext i
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]

theorem normalScale_matrix_det (k : Fin d) (a : ℝ) :
    Matrix.det (Matrix.diagonal (fun i : Fin d ↦ if i=k then a else 1))=a := by
  simp [Matrix.det_diagonal]

theorem map_volume_normalScale (k : Fin d) {a : ℝ} (ha : a≠0) :
    Measure.map (normalScale k a) volume=ENNReal.ofReal |a⁻¹| • volume := by
  rw [normalScale_matrix]
  have hdet := normalScale_matrix_det k a
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact ha),hdet]

theorem normalScale_single (k i : Fin d) (a : ℝ) :
    normalScale k a (Pi.single i 1)=(if i=k then a else 1) • Pi.single i 1 := by
  ext j
  by_cases hj : j=i
  · subst j
    simp
  · simp [hj]

theorem normalScale_on_boundary (k : Fin d) (a : ℝ) {x : Fin d→ℝ} (hx : x k=0) :
    normalScale k a x=x := by
  ext i
  by_cases hi : i=k <;> simp [hi,hx]

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Measure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

theorem normalScale_quasiMeasurePreserving (k : Fin d) {a : ℝ} (ha : a≠0) :
    Measure.QuasiMeasurePreserving (normalScale k a) volume volume := by
  refine ⟨(normalScale k a).continuous.measurable,?_⟩
  rw [map_volume_normalScale k ha]
  intro s hs
  simp [hs]

theorem memLp_normalScale (k : Fin d) {a : ℝ} (ha : a≠0)
    {p : ENNReal} {f : (Fin d→ℝ)→ℝ} (hf : MemLp f p volume) :
    MemLp (fun x ↦ f (normalScale k a x)) p volume := by
  have hm : MemLp f p (Measure.map (normalScale k a) volume) := by
    rw [map_volume_normalScale k ha]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (normalScale k a).continuous.measurable.aemeasurable

theorem integrable_normalScale (k : Fin d) {a : ℝ} (ha : a≠0)
    {f : (Fin d→ℝ)→ℝ} (hf : Integrable f) :
    Integrable (fun x ↦ f (normalScale k a x)) := by
  exact (memLp_one_iff_integrable).mp (memLp_normalScale k ha (memLp_one_iff_integrable.mpr hf))

theorem integral_normalScale (k : Fin d) {a : ℝ} (ha : a≠0) (f : (Fin d→ℝ)→ℝ) :
    (∫x,f (normalScale k a x))=|a⁻¹| *(∫x,f x) := by
  let e := (normalScaleEquiv k a ha).toHomeomorph.toMeasurableEquiv
  have he := integral_map_equiv (μ := volume) e f
  change (∫x,f x ∂Measure.map (normalScale k a) volume)=∫x,f (normalScale k a x) at he
  rw [map_volume_normalScale k ha,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)] at he
  exact he.symm

theorem setIntegral_normalScale_negative
    (k : Fin d) {a : ℝ} (ha : a<0) (f φ : (Fin d→ℝ)→ℝ) :
    (∫x in {x|x k<0},f (normalScale k a x)*φ x)=
      |a⁻¹| *(∫y in {y|0<y k},f y*φ (normalScale k a⁻¹ y)) := by
  have hneg : MeasurableSet {x : Fin d→ℝ|x k<0} := measurableSet_lt (measurable_pi_apply k) measurable_const
  have hpos : MeasurableSet {x : Fin d→ℝ|0<x k} := measurableSet_lt measurable_const (measurable_pi_apply k)
  let F : (Fin d→ℝ)→ℝ := {y : Fin d→ℝ|0<y k}.indicator (fun y ↦ f y*φ (normalScale k a⁻¹ y))
  have hF x : F (normalScale k a x)=
      {y : Fin d→ℝ|y k<0}.indicator (fun y ↦ f (normalScale k a y)*φ y) x := by
    have hiff : 0<normalScale k a x k ↔ x k<0 := by
      rw [normalScale_apply_same]
      constructor
      · intro h
        by_contra hn
        exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le (le_of_not_gt hn))) h
      · exact fun hx ↦ mul_pos_of_neg_of_neg ha hx
    by_cases hx : x k<0
    · simp only [F,indicator,Set.mem_ofPred_eq,hx,hiff.mpr hx,ite_true, if_true,
        normalScale_comp,inv_mul_cancel₀ ha.ne,normalScale_one]
    · have hn : ¬0<normalScale k a x k := fun h ↦ hx (hiff.mp h)
      simp only [F,indicator,Set.mem_ofPred_eq,hn,hx,ite_false, if_false]
  have h := integral_normalScale k ha.ne F
  simp_rw [hF] at h
  rw [integral_indicator hneg] at h
  simpa only [F,integral_indicator hpos] using h

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Extension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

theorem reflectionExtension_eq (k : Fin d) (a c : Fin N → ℝ)
    (u : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : 0 < x k) :
    reflectionExtension k a c u x = u x := by
  simp [reflectionExtension, hx, not_lt.mpr hx.le]

theorem memLp_reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ} {p : ENNReal}
    (hu : MemLp u p volume) : MemLp (reflectionExtension k a c u) p volume := by
  have hpos : MeasurableSet {x : Fin d → ℝ | 0 < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hneg : MeasurableSet {x : Fin d → ℝ | x k < 0} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  exact (hu.indicator hpos).add (memLp_finsetSum _ (fun j _ ↦
    ((memLp_normalScale k (ha j) hu).const_mul (c j)).indicator hneg))

theorem integrable_mul_compact_test {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ u x * φ x) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ
  apply (hu.norm.mul_const B).mono' (hu.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  exact ae_of_all _ (fun x ↦ by
    change ‖u x * φ x‖ ≤ ‖u x‖ * B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))

theorem hasCompactSupport_normalScale (k : Fin d) {a : ℝ} (ha : a ≠ 0)
    {φ : (Fin d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ φ (normalScale k a x)) := by
  apply HasCompactSupport.intro (K := normalScale k a⁻¹ '' tsupport φ)
    (hs.isCompact.image (normalScale k a⁻¹).continuous)
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply hx
  refine ⟨normalScale k a x, hm, ?_⟩
  simp [normalScale_comp, ha]

theorem integral_reflectionExtension_mul (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j < 0) {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫x, reflectionExtension k a c u x * φ x) =
      (∫x in {x | 0 < x k}, u x * φ x) +
      ∑j, c j * |(a j)⁻¹| *
        (∫x in {x | 0 < x k}, u x * φ (normalScale k (a j)⁻¹ x)) := by
  have hpos : MeasurableSet {x : Fin d → ℝ | 0 < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hneg : MeasurableSet {x : Fin d → ℝ | x k < 0} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  have hi0 := (integrable_mul_compact_test hu hφ hs).indicator hpos
  have hi (j : Fin N) := ((integrable_mul_compact_test
    (integrable_normalScale k (ha j).ne hu) hφ hs).const_mul (c j)).indicator hneg
  have heq (x : Fin d → ℝ) : reflectionExtension k a c u x * φ x =
      {x | 0 < x k}.indicator (fun x ↦ u x * φ x) x +
      ∑j, {x | x k < 0}.indicator (fun x ↦ c j * (u (normalScale k (a j) x) * φ x)) x := by
    simp only [reflectionExtension, add_mul, Finset.sum_mul]
    congr 1
    · by_cases hx : 0 < x k <;> simp [hx]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x k < 0 <;> simp [hx, mul_assoc]
  simp_rw [heq]
  rw [integral_add hi0 (MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi j)),
    MeasureTheory.integral_finsetSum _ (fun j _ ↦ hi j), integral_indicator hpos]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator hneg, integral_const_mul,
    setIntegral_normalScale_negative k (ha j)]
  ring

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

theorem contDiff_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    {φ : (Fin d → ℝ) → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (reflectionTest k a c φ) :=
  hφ.add (ContDiff.sum (fun j _ ↦ contDiff_const.mul (hφ.comp (normalScale k (a j)⁻¹).contDiff)))

theorem hasCompactSupport_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {φ : (Fin d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (reflectionTest k a c φ) := by
  have ht (s : Finset (Fin N)) : HasCompactSupport
      (fun x ↦ ∑j ∈ s, c j * φ (normalScale k (a j)⁻¹ x)) := by
    induction s using Finset.induction_on with
    | empty =>
      apply HasCompactSupport.intro (K := ∅) isCompact_empty
      intro x hx
      simp
    | @insert j s hj ih =>
      have hjc : HasCompactSupport (fun x ↦ c j * φ (normalScale k (a j)⁻¹ x)) :=
        (hasCompactSupport_normalScale k (inv_ne_zero (ha j)) hs).mul_left
      convert hjc.add ih using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp only [Finset.sum_insert hj, Pi.add_apply]
  exact hs.add (ht Finset.univ)

theorem reflectionTest_derivative (k i : Fin d) (a c : Fin N → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Fin d → ℝ) :
    fderiv ℝ (reflectionTest k a c φ) x (Pi.single i 1) =
      reflectionTest k a (fun j ↦ c j * (if i = k then (a j)⁻¹ else 1))
        (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x := by
  have hd := hφ.differentiable one_ne_zero
  have hs (j : Fin N) : HasFDerivAt
      (fun y ↦ c j * φ (normalScale k (a j)⁻¹ y))
      (c j • ((fderiv ℝ φ (normalScale k (a j)⁻¹ x)).comp
        (normalScale k (a j)⁻¹))) x :=
    ((hd _).hasFDerivAt.comp x (normalScale k (a j)⁻¹).hasFDerivAt).const_mul (c j)
  have he := ((hd x).hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ) (fun j _ ↦ hs j))).fderiv
  have hf : (φ + ∑j, fun y ↦ c j * φ (normalScale k (a j)⁻¹ y)) =
      reflectionTest k a c φ := by
    funext y
    simp [reflectionTest]
  rw [hf] at he
  rw [he]
  simp only [reflectionTest, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    normalScale_single, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integral_mul_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫x in {x | 0 < x k}, u x * reflectionTest k a c φ x) =
      (∫x in {x | 0 < x k}, u x * φ x) +
      ∑j, c j * (∫x in {x | 0 < x k}, u x * φ (normalScale k (a j)⁻¹ x)) := by
  have hi0 : IntegrableOn (fun x ↦ u x * φ x) {x | 0 < x k} :=
    (integrable_mul_compact_test hu hφ hs).integrableOn
  have hi (j : Fin N) : IntegrableOn
      (fun x ↦ c j * (u x * φ (normalScale k (a j)⁻¹ x))) {x | 0 < x k} :=
    ((integrable_mul_compact_test hu
    (hφ.comp (normalScale k (a j)⁻¹).continuous)
    (hasCompactSupport_normalScale k (inv_ne_zero (ha j)) hs)).const_mul (c j)).integrableOn
  have he (x : Fin d → ℝ) : u x * reflectionTest k a c φ x =
      u x * φ x + ∑j, c j * (u x * φ (normalScale k (a j)⁻¹ x)) := by
    simp only [reflectionTest,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_add hi0 (integrable_finsetSum _ (fun j _ ↦ hi j)),
    integral_finsetSum _ (fun j _ ↦ hi j)]
  simp_rw [integral_const_mul]

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d N : ℕ}

theorem reflection_weight_cancel (k i : Fin d) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    (c * (if i = k then a else 1) * |a⁻¹|) *
      (if i = k then a⁻¹ else 1) = c * |a⁻¹| := by
  by_cases hi : i = k
  · simp only [hi,ite_true, if_true]
    field_simp
  · simp [hi]

theorem reflectionTest_boundary (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j < 0) (hc : ∑j, c j = 1)
    (φ : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : x k = 0) :
    reflectionTest k a (fun j ↦ c j * a j * |(a j)⁻¹|) φ x = 0 := by
  have he (j : Fin N) : c j * a j * |(a j)⁻¹| = -c j := by
    rw [abs_of_neg (inv_neg''.mpr (ha j))]
    field_simp [(ha j).ne]
  simp only [reflectionTest,normalScale_on_boundary k _ hx,he,neg_mul,
    Finset.sum_neg_distrib,← Finset.sum_mul,hc,one_mul,add_neg_cancel]

/-- Finite reflection preserves a genuine weak derivative. The sole
matching condition is the zeroth moment in the normal direction. -/
theorem hasWeakDirectionalDerivative_reflection
    (k i : Fin d) (a c : Fin N → ℝ) (ha : ∀j, a j < 0)
    (hc : i = k → ∑j, c j = 1)
    {u g : (Fin d → ℝ) → ℝ} (hu : Integrable u) (hg : Integrable g)
    (hd : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k} (Pi.single i 1) u g) :
    OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1)
      (reflectionExtension k a c u)
      (reflectionExtension k a (fun j ↦ c j * (if i = k then a j else 1)) g) := by
  intro φ hφ hs
  let c' : Fin N → ℝ := fun j ↦ c j * (if i = k then a j else 1)
  let b : Fin N → ℝ := fun j ↦ c' j * |(a j)⁻¹|
  let ψ := reflectionTest k a b φ
  have hψ : ContDiff ℝ 1 ψ := contDiff_reflectionTest k a b hφ
  have hψs : HasCompactSupport ψ :=
    hasCompactSupport_reflectionTest k a b (fun j ↦ (ha j).ne) hs
  have hbdy : (Pi.single i (1 : ℝ) : Fin d → ℝ) k = 0 ∨ ∀x, x k = 0 → ψ x = 0 := by
    by_cases hik : i = k
    · right
      intro x hx
      simpa only [ψ,b,c',hik,ite_true, if_true] using reflectionTest_boundary k a c ha (hc hik) φ hx
    · left
      simp [Ne.symm hik]
  have he := halfspace_weak_test k (Pi.single i 1) hu hg hd ψ hψ hψs hbdy
  have hder (x : Fin d → ℝ) : fderiv ℝ ψ x (Pi.single i 1) =
      reflectionTest k a (fun j ↦ c j * |(a j)⁻¹|)
        (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x := by
    rw [reflectionTest_derivative k i a b hφ]
    congr 2
    funext j
    exact reflection_weight_cancel k i (ha j).ne (c j)
  have hφd : Continuous (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφds : HasCompactSupport (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    hs.fderiv_apply ℝ _
  simp_rw [hder] at he
  rw [integral_mul_reflectionTest k a b (fun j ↦ (ha j).ne) hg hφ.continuous hs,
    integral_mul_reflectionTest k a _ (fun j ↦ (ha j).ne) hu hφd hφds] at he
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  simp_rw [mul_comm (φ _) (reflectionExtension k a _ g _)]
  rw [integral_reflectionExtension_mul k a _ ha hg hφ.continuous hs,
    integral_reflectionExtension_mul k a c ha hu hφd hφds]
  exact he

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Support
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

theorem isCompact_reflectedSupport (k : Fin d) (a : Fin N → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) : IsCompact (reflectedSupport k a K) :=
  hK.union (isCompact_iUnion (fun j ↦ hK.image (normalScale k (a j)⁻¹).continuous))

theorem reflectionExtension_zero_off (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}
    (hu : ∀ᵐx, x ∉ K → u x = 0) :
    ∀ᵐx, x ∉ reflectedSupport k a K → reflectionExtension k a c u x = 0 := by
  have htrans (j : Fin N) : ∀ᵐx, normalScale k (a j) x ∉ K →
      u (normalScale k (a j) x) = 0 := (normalScale_quasiMeasurePreserving k (ha j)).ae hu
  have hall : ∀ᵐx, ∀j, normalScale k (a j) x ∉ K →
      u (normalScale k (a j) x) = 0 := by
    exact ae_all_iff.mpr htrans
  filter_upwards [hu, hall] with x hx ht
  intro hnot
  have hxK : x ∉ K := fun h ↦ hnot (Or.inl h)
  have hj (j : Fin N) : normalScale k (a j) x ∉ K := by
    intro h
    apply hnot
    right
    apply mem_iUnion.mpr
    refine ⟨j,normalScale k (a j) x,h,?_⟩
    simp [normalScale_comp,ha j]
  simp only [reflectionExtension]
  have hz := hx hxK
  have ht0 (j : Fin N) := ht j (hj j)
  simp [indicator_apply,hz,ht0]

theorem integrable_of_memLp_two_compact_support_pi {u : (Fin d → ℝ) → ℝ}
    (hu : MemLp u 2) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hs : ∀ᵐx, x ∉ K → u x = 0) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hi : IntegrableOn u K := (hu.restrict K).integrable (by norm_num)
  have he : u =ᵐ[volume] K.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h,hx h]
  exact (hi.integrable_indicator hK.measurableSet).congr he.symm

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d : ℕ}

theorem reflectionFamilyWeight_cons (N : ℕ) (k i : Fin d) (α : List (Fin d)) (j : Fin N) :
    reflectionFamilyWeight N k (i :: α) j =
      reflectionFamilyWeight N k α j * (if i = k then reflectionNode j else 1) := by
  by_cases hi : i = k
  · subst i
    simp [reflectionFamilyWeight,pow_succ,mul_assoc]
  · simp [reflectionFamilyWeight,hi]

theorem reflectionFamilyWeight_sum {N : ℕ} (k : Fin d) (α : List (Fin d))
    (hα : α.length < N) : ∑j, reflectionFamilyWeight N k α j = 1 := by
  apply reflectionCoefficient_moment
  exact lt_of_le_of_lt List.count_le_length hα

theorem reflectedDerivativeFamily_eq (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    {x : Fin d → ℝ} (hx : 0 < x k) : reflectedDerivativeFamily N k U α x = U α x :=
  reflectionExtension_eq k _ _ _ hx

theorem reflectedDerivativeFamily_memLp (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    (hU : MemLp (U α) 2) : MemLp (reflectedDerivativeFamily N k U α) 2 :=
  memLp_reflectionExtension k _ _ (fun j ↦ (reflectionNode_negative j).ne) hU

theorem reflectedDerivativeFamily_zero_off (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    {K : Set (Fin d → ℝ)} (hU : ∀ᵐx, x ∉ K → U α x = 0) :
    ∀ᵐx, x ∉ reflectedSupport k (@reflectionNode N) K →
      reflectedDerivativeFamily N k U α x = 0 :=
  reflectionExtension_zero_off k _ _ (fun j ↦ (reflectionNode_negative j).ne) hU

theorem reflectedDerivativeFamily_weakDerivative (N : ℕ) (k i : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    (hα : α.length < N) (hUi : Integrable (U α)) (hVi : Integrable (U (i :: α)))
    (hD : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
      (Pi.single i 1) (U α) (U (i :: α))) :
    OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1)
      (reflectedDerivativeFamily N k U α) (reflectedDerivativeFamily N k U (i :: α)) := by
  have h := hasWeakDirectionalDerivative_reflection k i reflectionNode
    (reflectionFamilyWeight N k α) reflectionNode_negative
    (fun _ ↦ reflectionFamilyWeight_sum k α hα) hUi hVi hD
  have hw : (fun j ↦ reflectionFamilyWeight N k α j *
      (if i = k then reflectionNode j else 1)) = reflectionFamilyWeight N k (i :: α) := by
    funext j
    exact (reflectionFamilyWeight_cons N k i α j).symm
  rw [hw] at h
  exact h

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

/-- Finite-order Sobolev embedding up to the flat boundary. The extension
is an actual finite linear combination of normal reflections, with
Lagrange coefficients matching all the required normal derivatives. -/
theorem exists_contDiff_halfspace_representative_of_compact_derivative_family
    {d N q : ℕ} (k : Fin d) (hN : d + q < N)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀α, α.length ≤ N → ∀ᵐx, x ∉ K → U α x = 0)
    (hU2 : ∀α, α.length ≤ N → MemLp (U α) 2)
    (hUD : ∀α, α.length < N → ∀i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
        (Pi.single i 1) (U α) (U (i :: α))) :
    ∃g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧
      ∀ᵐx, 0 < x k → U [] x = g x := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hUi (α : List (Fin d)) (hα : α.length ≤ N) : Integrable (U α) :=
    integrable_of_memLp_two_compact_support_pi (hU2 α hα) hK (hUK α hα)
  obtain ⟨g,hg,hgeq⟩ := exists_contDiff_pi_representative_of_compact_derivative_family
    hd hN (reflectedDerivativeFamily N k U)
    (isCompact_reflectedSupport k reflectionNode hK)
    (fun α hα ↦ reflectedDerivativeFamily_zero_off N k U α (hUK α hα))
    (fun α hα ↦ reflectedDerivativeFamily_memLp N k U α (hU2 α hα))
    (fun α hα i ↦ reflectedDerivativeFamily_weakDerivative N k i U α hα
      (hUi α hα.le) (hUi (i :: α) (by simpa using hα)) (hUD α hα i))
  refine ⟨g,hg,?_⟩
  filter_upwards [hgeq] with x hx
  intro hxk
  rw [reflectedDerivativeFamily_eq N k U [] hxk] at hx
  exact hx

theorem exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    {d N q : ℕ} (k : Fin d) (hN : d + q < N)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀α, α.length ≤ N → ∀ᵐx, x ∉ K → U α x = 0)
    (hUD : ∀α, α.length < N → ∀i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
        (Pi.single i 1) (U α) (U (i :: α))) :
    ∃g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧
      ∀ᵐx, 0 < x k → U [] x = g x :=
  exists_contDiff_halfspace_representative_of_compact_derivative_family k hN
    (fun α ↦ U α) hK hUK (fun α _ ↦ Lp.memLp (U α)) hUD

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SmoothGradient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

theorem contDiff_cellGradient {m : ℕ} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (OAI.Analysis.PDE.Variational.cellGradient η) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ η x (Pi.single i 1))
  exact (hη.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply contDiff_const

theorem exists_cellGradient_derivative_bound {m : ℕ} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x, ‖fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J := by
  have hg := contDiff_cellGradient hη
  have hgs := hasCompactSupport_cellGradient hs
  obtain ⟨J, hJ⟩ := ((hgs.fderiv (𝕜 := ℝ)).isCompact_range
    (hg.continuous_fderiv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).isBounded.exists_norm_le
  have hJ' : ∀ x, ‖fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J := fun x ↦ hJ _ (mem_range_self x)
  exact ⟨J, (norm_nonneg _).trans (hJ' 0), hJ'⟩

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

theorem iteratedCoordinateDerivative_append (α β : List (Fin (m + 1)))
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) :
    iteratedCoordinateDerivative (α ++ β) f =
      iteratedCoordinateDerivative α (iteratedCoordinateDerivative β f) := by
  induction α with
  | nil => rfl
  | cons i α ih => simp only [List.cons_append, iteratedCoordinateDerivative, ih]

theorem contDiff_coordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin (m + 1)) : ContDiff ℝ ∞ (coordinateDerivative f i) :=
  (hf.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply contDiff_const

theorem contDiff_iteratedCoordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (α : List (Fin (m + 1))) :
    ContDiff ℝ ∞ (iteratedCoordinateDerivative α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact contDiff_coordinateDerivative ih i

theorem hasCompactSupport_iteratedCoordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : HasCompactSupport f) (α : List (Fin (m + 1))) :
    HasCompactSupport (iteratedCoordinateDerivative α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact ih.fderiv_apply ℝ (Pi.single i 1)

theorem SmoothBounded.bound {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : SmoothBounded f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := hf.2 []

theorem SmoothBounded.partial {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) (i : Fin (m + 1)) : SmoothBounded (coordinateDerivative f i) := by
  refine ⟨contDiff_coordinateDerivative hf.1 i, ?_⟩
  intro α
  simpa only [iteratedCoordinateDerivative_append, iteratedCoordinateDerivative] using hf.2 (α ++ [i])

theorem smoothBounded_of_hasCompactSupport {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : SmoothBounded f := by
  refine ⟨hf, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := ((hasCompactSupport_iteratedCoordinateDerivative hs α).isCompact_range
    (contDiff_iteratedCoordinateDerivative hf α).continuous).isBounded.exists_norm_le
  exact ⟨C, fun x ↦ hC _ (mem_range_self x)⟩

theorem smoothBounded_const (c : E) : SmoothBounded (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ c) := by
  refine ⟨contDiff_const, ?_⟩
  have hc (α : List (Fin (m + 1))) : ∃ b : E,
      iteratedCoordinateDerivative α (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ c) = fun _ ↦ b := by
    induction α with
    | nil => exact ⟨c, rfl⟩
    | cons i α ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨0, ?_⟩
      simp only [iteratedCoordinateDerivative, hb]
      funext x
      exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] E ↦ L (Pi.single i 1))
        (hasFDerivAt_const (𝕜 := ℝ) (c := b) x).fderiv
  intro α
  obtain ⟨b, hb⟩ := hc α
  exact ⟨‖b‖, fun x ↦ by rw [hb]⟩

theorem iteratedCoordinateDerivative_add {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : List (Fin (m + 1))) :
    iteratedCoordinateDerivative α (f + g) =
      iteratedCoordinateDerivative α f + iteratedCoordinateDerivative α g := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedCoordinateDerivative, ih]
    funext x
    exact congrArg (fun L ↦ L (Pi.single i 1))
      (((contDiff_iteratedCoordinateDerivative hf α).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt.add
        ((contDiff_iteratedCoordinateDerivative hg α).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt).fderiv

theorem SmoothBounded.add {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) (hg : SmoothBounded g) : SmoothBounded (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  obtain ⟨D, hD⟩ := hg.2 α
  refine ⟨C + D, ?_⟩
  intro x
  rw [iteratedCoordinateDerivative_add hf.1 hg.1]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_SmoothBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedCoordinateDerivative_map (L : E →L[ℝ] F)
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    (α : List (Fin (m + 1))) :
    iteratedCoordinateDerivative α (fun x => L (f x)) =
      fun x => L (iteratedCoordinateDerivative α f x) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedCoordinateDerivative, ih]
    funext x
    have hd := L.hasFDerivAt.comp x
      ((contDiff_iteratedCoordinateDerivative hf α).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt
    exact congrArg (fun T => T (Pi.single i 1)) hd.fderiv

theorem SmoothBounded.map (L : E →L[ℝ] F) {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) : SmoothBounded (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  refine ⟨‖L‖ * C, ?_⟩
  intro x
  rw [iteratedCoordinateDerivative_map L hf.1]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L))

/-- A smooth function which is constant outside a compact set has all
coordinate derivatives bounded. -/
theorem smoothBounded_of_eq_const_off_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : E)
    (he : ∀ x ∉ K, f x = c) : SmoothBounded f := by
  have hs : HasCompactSupport (fun x => f x - c) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  have hb := (smoothBounded_of_hasCompactSupport (hf.sub contDiff_const) hs).add
    (smoothBounded_const c)
  have heq : ((fun x => f x - c) + fun x => c) = f := by
    funext x
    simp only [Pi.add_apply, sub_add_cancel]
  rwa [heq] at hb

theorem smoothBounded_inv_of_eq_const_off_compact
    {a : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (ha : ContDiff ℝ ∞ a) (hne : ∀ x, a x ≠ 0)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : ℝ)
    (he : ∀ x ∉ K, a x = c) : SmoothBounded (fun x => (a x)⁻¹) := by
  exact smoothBounded_of_eq_const_off_compact (ha.inv hne) hK c⁻¹
    (fun x hx => congrArg Inv.inv (he x hx))

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_CoefficientBounds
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

theorem exists_fderiv_bound_of_eq_const_off_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : E)
    (he : ∀ x ∉ K, f x = c) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ D := by
  have hs : HasCompactSupport (fun x => f x - c) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  have hdiff : ContDiff ℝ 1 (fun x => f x - c) := (hf.sub contDiff_const).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  obtain ⟨D, hD⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hdiff.continuous_fderiv one_ne_zero)
  have heq (x) : fderiv ℝ (fun x => f x - c) x = fderiv ℝ f x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.sub_const c).fderiv
  refine ⟨D, (norm_nonneg _).trans (hD 0), ?_⟩
  intro x
  simpa only [heq] using hD x

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Completion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Completion of actual test gradients.  The scalar-value map is constructed
by extending the Poincaré-controlled test-value map. -/

open Set
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {T H Y : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem norm_completedValue_le (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (u : GradientCompletion g) :
    ‖completedValue g v u‖ ≤ C * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_testGradient g) C hC u

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Tests
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem testValueMap_poincare (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicTests Ω P) :
    ‖testValueMap a b Ω P u‖ ≤ (2 * (b j-a j)) * ‖testGradientMap a b Ω P u‖ := by
  apply cell_poincare_gradient a b hab j (periodicTest_contDiff_one u)
  intro y hy
  exact u.property.2.1 _ (hface y hy)

theorem periodicValue_test (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicTests Ω P) :
    periodicValue a b Ω P (periodicTestEmbedding a b Ω P u) = testValueMap a b Ω P u :=
  completedValue_testGradient _ _ (testValueMap_poincare a b hab Ω P j hface) u

theorem norm_periodicValue_le (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicH10 a b Ω P) :
    ‖periodicValue a b Ω P u‖ ≤ (2 * (b j-a j)) * ‖u‖ :=
  norm_completedValue_le _ _ (testValueMap_poincare a b hab Ω P j hface) u

theorem denseRange_periodicTestEmbedding (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m)) : DenseRange (periodicTestEmbedding a b Ω P) :=
  denseRange_testGradient _

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_WeakGradient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem continuous_coordinateTestVector (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : Continuous φ) : Continuous (coordinateTestVector j φ) :=
  hφ.smul continuous_const

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ZeroExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem integral_mul_cellZeroExtension (a b : CellCoordinates m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (g : CellCoordinates m → ℝ) :
    (∫ x, g x * cellZeroExtension a b f x) = ∫ x in Icc a b, g x * f x := by
  have h : (fun x ↦ g x * cellZeroExtension a b f x) =
      (Icc a b).indicator (fun x ↦ g x * f x) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [cellZeroExtension, hx]
  rw [h, integral_indicator measurableSet_Icc]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CoordinateLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem coordinate_translate_off_cell (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    {φ : CellCoordinates m → ℝ} (hs : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) (z : J → ℤ) (hz : z≠0) :
    φ (x + coordinatePeriodShift J (b-a) z) = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, z i≠0 := by
    by_contra h
    apply hz
    ext i
    simpa using not_exists.mp h i
  have hy := hs (subset_tsupport _ hne) i
  simp only [Pi.add_apply, coordinatePeriodShift_apply, Pi.sub_apply] at hy
  have hai := hx.1 i
  have hbi := hx.2 i
  have hlen := hL i i.property
  rcases (show z i ≤ -1 ∨ 1 ≤ z i by omega) with hneg | hpos
  · have hzR : (z i : ℝ) ≤ -1 := by exact_mod_cast hneg
    nlinarith [mul_le_mul_of_nonneg_right hzR (sub_nonneg.mpr hlen.le)]
  · have hzR : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hpos
    nlinarith [mul_le_mul_of_nonneg_right hzR (sub_nonneg.mpr hlen.le)]

theorem coordinatePeriodization_eq (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    {φ : CellCoordinates m → ℝ} (hs : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) :
    discretePeriodization (coordinatePeriodShift J (b-a)) φ x = φ x :=
  discretePeriodization_eq_self _ _ _ (coordinate_translate_off_cell J a b hL hs hx)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodizedTests
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem cellInterior_subset_Icc (a b : CellCoordinates m) : cellInterior a b ⊆ Icc a b := by
  intro x hx
  exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2.le⟩

theorem periodizedTest_eq (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hcell : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) :
    (periodizedTest J a b hL Ω hΩ φ hφ hc hs).val x = φ x :=
  coordinatePeriodization_eq J a b hL hcell hx

theorem periodizedTest_gradient_eq (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hcell : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈cellInterior a b) :
    cellGradient (periodizedTest J a b hL Ω hΩ φ hφ hc hs) x = cellGradient φ x := by
  have heq : (periodizedTest J a b hL Ω hΩ φ hφ hc hs : CellCoordinates m → ℝ) =ᶠ[𝓝 x] φ := by
    filter_upwards [(isOpen_cellInterior a b).mem_nhds hx] with y hy
    exact periodizedTest_eq J a b hL Ω hΩ φ hφ hc hs hcell (cellInterior_subset_Icc a b hy)
  ext i
  simp only [cellGradient_apply, heq.fderiv_eq]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_VariationalEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

theorem coefficientEnergy_apply (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    coefficientEnergy A hA hM hAM g h = inner ℝ g (coefficientLpCLM A hA hM hAM h) := rfl

theorem coefficientEnergy_eq_integral (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    coefficientEnergy A hA hM hAM g h = ∫ x, inner ℝ (g x) (A x (h x)) ∂μ := by
  rw [coefficientEnergy_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientLpCLM_ae A hA hM hAM h] with x hx
  rw [hx]

theorem integrable_coefficient_pairing (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    Integrable (fun x ↦ inner ℝ (g x) (A x (h x))) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) g (coefficientLpCLM A hA hM hAM h)).congr
  filter_upwards [coefficientLpCLM_ae A hA hM hAM h] with x hx
  rw [hx]

/-- Pointwise uniform ellipticity gives the exact L² coercivity constant. -/
theorem coefficientEnergy_lower_bound (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M)
    (hell : ∀ᵐ x ∂μ, ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : Lp E 2 μ) : lam * ‖g‖ ^ 2 ≤ coefficientEnergy A hA hM hAM g g := by
  rw [coefficientEnergy_eq_integral]
  calc
    lam * ‖g‖ ^ 2 = ∫ x, lam * inner ℝ (g x) (g x) ∂μ := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, inner ℝ (g x) (A x (g x)) ∂μ := by
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) g g).const_mul lam)
        (integrable_coefficient_pairing A hA hM hAM g g)
      filter_upwards [hell] with x hx
      simpa only [real_inner_self_eq_norm_sq] using hx (g x)

theorem coefficientEnergy_isCoercive (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂μ, ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    IsCoercive (coefficientEnergy A hA hM hAM) := by
  refine ⟨lam, hlam, ?_⟩
  intro g
  simpa only [pow_two, mul_assoc] using
    coefficientEnergy_lower_bound A hA hM hAM hell g

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_LaxMilgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem isCoercive_flip (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    IsCoercive B.flip := by
  obtain ⟨C, hC, h⟩ := hB
  exact ⟨C, hC, h⟩

theorem laxMilgramSolution_eq (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) (v : V) : B (laxMilgramSolution B hB l) v = l v := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  simp [laxMilgramSolution, InnerProductSpace.toDual_symm_apply]

theorem laxMilgramSolution_unique (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) {u : V} (hu : ∀ v, B u v = l v) :
    u = laxMilgramSolution B hB l := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [hB.continuousLinearEquivOfBilin_apply,
    hB.continuousLinearEquivOfBilin_apply, hu, laxMilgramSolution_eq]

theorem exists_unique_bilinear_solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (l : V →L[ℝ] ℝ) : ∃! u, ∀ v, B u v = l v :=
  ⟨laxMilgramSolution B hB l, laxMilgramSolution_eq B hB l,
    fun _ h ↦ laxMilgramSolution_unique B hB l h⟩

end Hilbert

variable {m : ℕ}

theorem periodicEnergy_isCoercive (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (B : Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ)
    (hB : IsCoercive B) : IsCoercive (periodicEnergy a b Ω P B) := by
  obtain ⟨C, hC, h⟩ := hB
  exact ⟨C, hC, fun u ↦ h u.val⟩

theorem periodicLoad_eq_integral (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (v : PeriodicH10 a b Ω P) :
    periodicLoad a b Ω P f v = ∫ x in Icc a b, f x * periodicValue a b Ω P v x := by
  change inner ℝ f (periodicValue a b Ω P v) = _
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem periodicEnergy_coefficient (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M)
    (u v : PeriodicH10 a b Ω P) :
    periodicEnergy a b Ω P (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM).flip u v =
      ∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x)) :=
  OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral A hA hM hAM v.val u.val

/-- Existence and uniqueness in the concrete closed test-gradient space for every
bounded measurable uniformly elliptic coefficient field and every L² load. -/
theorem exists_unique_periodic_weak_solution (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃! u : PeriodicH10 a b Ω P, ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x := by
  let B := (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM).flip
  have hB : IsCoercive B := isCoercive_flip _
    (OAI.Analysis.PDE.Dirichlet.coefficientEnergy_isCoercive A hA hM hAM hlam hell)
  have h := exists_unique_bilinear_solution (periodicEnergy a b Ω P B)
    (periodicEnergy_isCoercive a b Ω P B hB) (periodicLoad a b Ω P f)
  simpa only [B, periodicEnergy_coefficient, periodicLoad_eq_integral] using h

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_WeakSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem periodic_weak_solution_test (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (u : PeriodicH10 a b Ω P)
    (hu : ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x)
    (φ : PeriodicTests Ω P) :
    (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
      ∫ x in Icc a b, f x * φ.val x := by
  have h := hu (periodicTestEmbedding a b Ω P φ)
  rw [periodicValue_test a b hab Ω P k hΩ φ] at h
  have hg : (fun x ↦ testGradientMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)]
      cellGradient φ := (memLp_continuous_cell a b
        (continuous_cellGradient (periodicTest_contDiff_one φ))).coeFn_toLp
  have hv : (fun x ↦ testValueMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)]
      (φ : CellCoordinates m → ℝ) :=
    (memLp_continuous_cell a b (periodicTest_contDiff φ).continuous).coeFn_toLp
  calc
    _ = ∫ x in Icc a b,
        inner ℝ ((periodicTestEmbedding a b Ω P φ).val x) (A x (u.val x)) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      change inner ℝ _ _ = inner ℝ (testGradientMap a b Ω P φ x) _
      rw [hx]
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]

theorem periodic_weak_solution_bound (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (_ : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (u : PeriodicH10 a b Ω P)
    (hu : ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x) :
    lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  have henergy : lam * ‖u‖^2 ≤ ‖f‖ * ((2 * (b k-a k)) * ‖u‖) := by
    calc
      _ ≤ OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM u.val u.val :=
        OAI.Analysis.PDE.Dirichlet.coefficientEnergy_lower_bound A hA hM hAM hell u.val
      _ = inner ℝ f (periodicValue a b Ω P u) := by
        rw [OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral, hu u, L2.inner_def]
        congr 1
        funext x
        simp [RCLike.inner_apply, mul_comm]
      _ ≤ ‖f‖ * ‖periodicValue a b Ω P u‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_periodicValue_le a b hab Ω P k hΩ u) (norm_nonneg _)
  by_cases hz : ‖u‖=0
  · rw [hz, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hab k))) (norm_nonneg _)
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz))).mp
    nlinarith [henergy]

/-- Actual smooth-test weak Dirichlet solution with its energy estimate. -/
theorem exists_periodic_weak_solution (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω P,
      (∀ φ : PeriodicTests Ω P,
        (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
          ∫ x in Icc a b, f x * φ.val x) ∧
      lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  obtain ⟨u, hu, _⟩ := exists_unique_periodic_weak_solution a b Ω P A hA hM hAM hlam hell f
  exact ⟨u, periodic_weak_solution_test a b hab Ω P k hΩ A f u hu,
    periodic_weak_solution_bound a b hab Ω P k hΩ A hA hM hAM hlam hell f u hu⟩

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

theorem periodic_weak_solution_compact_test (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ ψ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * ψ.val x)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω ∩ cellInterior a b) :
    (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
      ∫ x in Icc a b, f x * φ x := by
  have hsΩ : tsupport φ ⊆ Ω := fun x hx ↦ (hs hx).1
  have hsc : tsupport φ ⊆ cellInterior a b := fun x hx ↦ (hs hx).2
  let ψ := periodizedTest J a b hL Ω hΩ φ hφ hc hsΩ
  calc
    _ = ∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x)) := by
      apply integral_congr_ae
      filter_upwards [ae_cellInterior a b] with x hx
      rw [show cellGradient ψ x = cellGradient φ x from
        periodizedTest_gradient_eq J a b hL Ω hΩ φ hφ hc hsΩ hsc hx]
    _ = _ := hu ψ
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      change f x * ψ.val x = f x * φ x
      rw [show ψ.val x = φ x from periodizedTest_eq J a b hL Ω hΩ φ hφ hc hsΩ hsc hx]

theorem coefficientCellFlux_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) :
    coefficientCellFlux a b Ω P A hA hM hAM u =ᵐ[volume]
      (fun x ↦ A x (cellZeroExtension a b u.val x)) := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp
    (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM_ae A hA hM hAM u.val)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa only [coefficientCellFlux, cellZeroExtension, indicator_of_mem hxc] using hx hxc
  · simp [coefficientCellFlux, cellZeroExtension, hxc]

theorem integral_coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) (w : CellCoordinates m → CellVectors m) :
    (∫ x, inner ℝ (coefficientCellFlux a b Ω P A hA hM hAM u x) (w x)) =
      ∫ x in Icc a b, inner ℝ (A x (u.val x)) (w x) := by
  have hpoint : (fun x ↦ inner ℝ (coefficientCellFlux a b Ω P A hA hM hAM u x) (w x)) =
      (Icc a b).indicator
        (fun x ↦ inner ℝ (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val x) (w x)) := by
    funext x
    by_cases hx : x∈Icc a b <;> simp [coefficientCellFlux, cellZeroExtension, hx]
  rw [hpoint, integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [OAI.Analysis.PDE.Dirichlet.coefficientLpCLM_ae A hA hM hAM u.val] with x hx
  rw [hx]

/-- The actual local PDE against arbitrary compactly supported smooth tests. -/
theorem coefficientCellFlux_localEquation (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ ψ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * ψ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω ∩ cellInterior a b)
      (coefficientCellFlux a b Ω (coordinatePeriodSet J (b-a)) A hA hM hAM u)
      (cellZeroExtension a b f) := by
  intro φ hφ hc hs
  rw [integral_coefficientCellFlux]
  calc
    _ = ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
      congr 1
      funext x
      exact real_inner_comm _ _
    _ = ∫ x in Icc a b, f x * φ x :=
      periodic_weak_solution_compact_test J a b hL Ω hΩ A f u hu φ hφ hc hs
    _ = _ := by
      simpa only [mul_comm] using (integral_mul_cellZeroExtension a b f φ).symm

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ExtensionMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem cellZeroExtensionL2_ae (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtensionL2 a b f =ᵐ[volume] cellZeroExtension a b f :=
  (memLp_cellZeroExtension a b f).coeFn_toLp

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

theorem periodicH1Pair_value_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω P) :
    (periodicH1Pair a b Ω P u).1 =ᵐ[volume] cellZeroExtension a b (periodicValue a b Ω P u) :=
  cellZeroExtensionL2_ae a b _

theorem periodicH1Pair_gradient_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω P) :
    (periodicH1Pair a b Ω P u).2 =ᵐ[volume] cellZeroExtension a b u.val :=
  cellZeroExtensionL2_ae a b _

theorem cellZeroExtension_cellToL2 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    cellZeroExtensionL2 a b (cellToL2 a b f hf) =ᵐ[volume] (Icc a b).indicator f := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (memLp_continuous_cell a b hf).coeFn_toLp
  filter_upwards [cellZeroExtensionL2_ae a b (cellToL2 a b f hf), h] with x hx hy
  rw [hx]
  by_cases hxc : x∈Icc a b
  · simpa only [cellZeroExtension, indicator_of_mem hxc, cellToL2] using hy hxc
  · simp [cellZeroExtension, hxc]

theorem periodicH1Pair_test_value_ae (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicTests Ω P) :
    (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)).1 =ᵐ[volume]
      (Icc a b).indicator u.val := by
  change cellZeroExtensionL2 a b (periodicValue a b Ω P (periodicTestEmbedding a b Ω P u)) =ᵐ[volume] _
  rw [periodicValue_test a b hab Ω P k hface]
  exact cellZeroExtension_cellToL2 a b u.val (periodicTest_contDiff u).continuous

theorem periodicH1Pair_test_gradient_ae (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m)) (u : PeriodicTests Ω P) :
    (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)).2 =ᵐ[volume]
      (Icc a b).indicator (cellGradient u.val) :=
  cellZeroExtension_cellToL2 a b _ (continuous_cellGradient (periodicTest_contDiff_one u))

theorem cellGradient_zero_off_tsupport {η : CellCoordinates m → ℝ} {x : CellCoordinates m}
    (hx : x∉tsupport η) : cellGradient η x = 0 := by
  ext i
  simp [cellGradient_apply, fderiv_of_notMem_tsupport ℝ hx]

theorem cutoff_periodicH1Pair_test (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η ⊆ Icc a b)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (u : PeriodicTests Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)) =
      OAI.Analysis.PDE.Weak.smoothH1Pair (fun x ↦ η x * u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_value_ae η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)),
      periodicH1Pair_test_value_ae a b hab Ω P k hface u,
      OAI.Analysis.PDE.Weak.smoothH1Pair_value_ae (fun x ↦ η x*u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right]
      with x hx hy hz
    rw [hx, hy, hz]
    by_cases hxc : x∈Icc a b
    · simp [hxc]
    · have he : η x=0 := by
        by_contra hne
        exact hxc (hcell (subset_tsupport _ hne))
      simp [hxc, he]
  · apply Lp.ext
    filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_gradient_ae η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)),
      periodicH1Pair_test_value_ae a b hab Ω P k hface u,
      periodicH1Pair_test_gradient_ae a b Ω P u,
      OAI.Analysis.PDE.Weak.smoothH1Pair_gradient_ae (fun x ↦ η x*u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right]
      with x hx hy hz hw
    rw [hx, hy, hz, hw,
      OAI.Analysis.PDE.Weak.cellGradient_mul (hη.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) ((periodicTest_contDiff u).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    by_cases hxc : x∈Icc a b
    · simp [hxc]
    · have hout : x∉tsupport η := fun h ↦ hxc (hcell h)
      have he : η x=0 := by
        by_contra hne
        exact hout (subset_tsupport _ hne)
      simp [hxc, he, cellGradient_zero_off_tsupport hout]

/-- Every compactly localized variational solution belongs to the genuine smooth
H¹ graph closure; no weak-to-strong approximation theorem is assumed. -/
theorem cutoff_periodicH1Pair_mem_H1Zero (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η ⊆ Icc a b)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    {Ω' : Set (CellCoordinates m)} (hΩ' : tsupport η ⊆ Ω') (u : PeriodicH10 a b Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (periodicH1Pair a b Ω P u) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω' := by
  have hclosed : IsClosed {v : PeriodicH10 a b Ω P |
      OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (periodicH1Pair a b Ω P v) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω'} :=
    isClosed_closure.preimage ((OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK).continuous.comp
      (periodicH1Pair a b Ω P).continuous)
  apply closure_minimal (s := Set.range (periodicTestEmbedding a b Ω P)) ?_ hclosed
    (denseRange_periodicTestEmbedding a b Ω P u)
  rintro v ⟨t, rfl⟩
  change OAI.Analysis.PDE.Weak.cutoffH1Pair η _ hM hK (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P t)) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω'
  rw [cutoff_periodicH1Pair_test a b hab Ω P k hface η hη hc hcell hM hK t]
  apply OAI.Analysis.PDE.Weak.smoothH1Pair_mem_H1Zero
  exact fun x hx ↦ hΩ' (tsupport_mul_subset_left hx)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_LocalizedEquation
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

theorem weakEquation_congr_on {Ω Ω' : Set (CellCoordinates m)}
    {H H' : CellCoordinates m → CellVectors m} {f f' : CellCoordinates m → ℝ}
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f) (hsub : Ω'⊆Ω)
    (hH : ∀ᵐ x ∂volume, x∈Ω' → H' x=H x)
    (hf : ∀ᵐ x ∂volume, x∈Ω' → f' x=f x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω' H' f' := by
  intro φ hφ hc hs
  calc
    _ = ∫ x, inner ℝ (H x) (cellGradient φ x) := by
      apply integral_congr_ae
      filter_upwards [hH] with x hx
      by_cases hxo : x∈Ω'
      · rw [hx hxo]
      · have ht : x∉tsupport φ := fun ht ↦ hxo (hs ht)
        rw [cellGradient_zero_off_tsupport ht]
        simp
    _ = ∫ x, f x * φ x := hweak φ hφ hc (hs.trans hsub)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      by_cases hxo : x∈Ω'
      · rw [hx hxo]
      · have hzero : φ x=0 := by
          by_contra hne
          exact hxo (hs (subset_tsupport _ hne))
        simp only [hzero, mul_zero]

theorem cellGradient_eq_zero_of_eq_one {Ω : Set (CellCoordinates m)} (hΩ : IsOpen Ω)
    {η : CellCoordinates m → ℝ} (hη : ∀ x∈Ω, η x=1)
    {x : CellCoordinates m} (hx : x∈Ω) : cellGradient η x=0 := by
  have heq : η =ᶠ[𝓝 x] (fun _ ↦ (1:ℝ)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hη y hy
  ext i
  simp only [cellGradient_apply, heq.fderiv_eq, WithLp.ofLp_zero, Pi.zero_apply]
  exact congrArg (fun L : CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1))
    (hasFDerivAt_const (c := (1:ℝ)) x).fderiv

theorem cutoffH1Pair_eq_on (Ω : Set (CellCoordinates m)) (hΩ : IsOpen Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (hone : ∀ x∈Ω, η x=1) (p : OAI.Analysis.PDE.Weak.H1Pair m) :
    ∀ᵐ x ∂volume, x∈Ω →
      (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).1 x=p.1 x ∧
      (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).2 x=p.2 x := by
  filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_value_ae η hη hM hK p,
    OAI.Analysis.PDE.Weak.cutoffH1Pair_gradient_ae η hη hM hK p] with x hv hg
  intro hx
  rw [hv, hg, hone x hx, cellGradient_eq_zero_of_eq_one hΩ hone hx]
  simp

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_H1WeakGradient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The gradient component of the H¹ graph completion is the actual
distributional gradient of its value component. -/

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem H1Zero.weak_derivative {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {q : H1Pair m}
    (hq : q ∈ H1Zero Ω) (j : Fin (m + 1))
    (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ x, (q.2 x) j * φ x) = -(∫ x, q.1 x * fderiv ℝ φ x (Pi.single j 1)) := by
  let dφ := fun x => fderiv ℝ φ x (Pi.single j 1)
  have hdc : Continuous dφ := OAI.Analysis.PDE.Green.continuous_directional hφ _
  have hds : HasCompactSupport dφ := hs.fderiv_apply ℝ _
  have hd : MemLp dφ 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hvc : Continuous (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := OAI.Analysis.PDE.Variational.continuous_coordinateTestVector j hφ.continuous
  have hvs : HasCompactSupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := by
    change HasCompactSupport ((fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) ∘ φ)
    apply hs.comp_left
    simp
  have hv : MemLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) 2 volume := hvc.memLp_of_hasCompactSupport hvs
  let Dφ := hd.toLp dφ
  let Vφ := hv.toLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ)
  have hleft (p : H1Pair m) : inner ℝ Vφ p.2 = ∫ x, φ x * (p.2 x) j := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    change inner ℝ (hv.toLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) x) (p.2 x) = _
    rw [hx, OAI.Analysis.PDE.Variational.inner_coordinateTestVector]
  have hright (p : H1Pair m) : inner ℝ Dφ p.1 = ∫ x, dφ x * p.1 x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    change inner ℝ (hd.toLp dφ x) (p.1 x) = _
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hc : IsClosed {p : H1Pair m | inner ℝ Vφ p.2 = -inner ℝ Dφ p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  have hmain : inner ℝ Vφ q.2 = -inner ℝ Dφ q.1 := by
    apply closure_minimal (s := smoothH1Graph Ω) _ hc hq
    rintro p ⟨u, hu, hus, _, rfl⟩
    change inner ℝ Vφ (smoothH1Pair u hu hus).2 = -inner ℝ Dφ (smoothH1Pair u hu hus).1
    rw [hleft, hright]
    have hgu : (smoothH1Pair u hu hus).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hus)).coeFn_toLp
    have hvu : (smoothH1Pair u hu hus).1 =ᵐ[volume] u :=
      (hu.continuous.memLp_of_hasCompactSupport hus).coeFn_toLp
    have hli : (∫ x, φ x * ((smoothH1Pair u hu hus).2 x) j) =
        ∫ x, φ x * fderiv ℝ u x (Pi.single j 1) := by
      apply integral_congr_ae
      filter_upwards [hgu] with x hx
      rw [hx]
      rfl
    have hri : (∫ x, dφ x * (smoothH1Pair u hu hus).1 x) = ∫ x, dφ x * u x := by
      apply integral_congr_ae
      filter_upwards [hvu] with x hx
      rw [hx]
    rw [hli, hri]
    exact OAI.Analysis.PDE.Green.integral_directional_by_parts hφ (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs (Pi.single j 1)
  rw [hleft, hright] at hmain
  simpa only [dφ, mul_comm] using hmain

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Mixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Componentwise distributional derivatives and symmetry of mixed
derivatives of the actual H¹ gradient. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem HasWeakDirectionalDerivativeOn.component
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hd : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (j : Fin (m + 1)) (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω) :
    (∫ x, g x j * φ x) = -(∫ x, u x j * fderiv ℝ φ x v) := by
  have ht : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := hφ.smul contDiff_const
  have hts : HasCompactSupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := by
    change HasCompactSupport ((fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) ∘ φ)
    apply hs.comp_left
    simp
  have hsub : tsupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hΩ
    change tsupport (fun x => φ x • EuclideanSpace.single j (1 : ℝ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp only [hz, zero_smul])
  have he := hd (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) ht hts hsub
  have hf (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) x v =
        OAI.Analysis.PDE.Variational.coordinateTestVector j (fun x => fderiv ℝ φ x v) x := by
    have h := ((hφ.differentiable (by norm_num) x).hasFDerivAt.smul_const
      (EuclideanSpace.single j (1 : ℝ))).fderiv
    exact congrArg (fun L => L v) h
  have hi (w : OAI.Analysis.PDE.Variational.CellVectors m) (ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ w (OAI.Analysis.PDE.Variational.coordinateTestVector j ψ x) = w j * ψ x := by
    rw [real_inner_comm, OAI.Analysis.PDE.Variational.inner_coordinateTestVector, mul_comm]
  simpa only [hf, hi] using he

theorem H1Zero.mixed_weak_pairing {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (i j : Fin (m + 1))
    (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    (∫ x, p.2 x j * fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x, p.2 x i * fderiv ℝ φ x (Pi.single j 1) := by
  have hi : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hφ (by norm_num) _
  have hj : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single j 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hφ (by norm_num) _
  rw [OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j _ hi (hs.fderiv_apply ℝ _),
    OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp i _ hj (hs.fderiv_apply ℝ _)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact congrArg (fun t => p.1 x * t)
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm hφ (Pi.single j 1) (Pi.single i 1) x)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Recovery of the normal flux derivative from the weak divergence
equation and the tangential flux derivatives. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem memLp_cell_component {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : MemLp H 2 volume) (i : Fin (m + 1)) : MemLp (fun x => H x i) 2 volume := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact ((ContinuousLinearMap.proj i).comp e).comp_memLp' hH

theorem WeakDivergenceEquation.normal_flux_derivative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hweak : WeakDivergenceEquation Ω H f)
    (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hpartial : ∀ i, i ≠ k → ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g i x * φ x) = -(∫ x, H x i * fderiv ℝ φ x (Pi.single i 1))) :
    MemLp (fun x => -f x - ∑ i ∈ Finset.univ.erase k, g i x) 2 volume ∧
      ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, (-f x - ∑ i ∈ Finset.univ.erase k, g i x) * φ x) =
        -(∫ x, H x k * fderiv ℝ φ x (Pi.single k 1)) := by
  have hsum : MemLp (fun x => ∑ i ∈ Finset.univ.erase k, g i x) 2 volume :=
    memLp_finsetSum _ (fun i _ => hg i)
  refine ⟨hf.neg.sub hsum, ?_⟩
  intro φ hφ hs hφΩ
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hD (i : Fin (m + 1)) : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) 2 volume := by
    exact (OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) _).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hi (i : Fin (m + 1)) : Integrable (fun x => H x i * fderiv ℝ φ x (Pi.single i 1)) :=
    (memLp_cell_component hH i).integrable_mul (hD i)
  have hgφ (i : Fin (m + 1)) : Integrable (fun x => g i x * φ x) :=
    (hg i).integrable_mul hφ2
  have hfφ : Integrable (fun x => f x * φ x) := hf.integrable_mul hφ2
  have he := hweak φ hφ hs hφΩ
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) = ∑ i, H x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner] at he
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  have herase : (∑ i ∈ Finset.univ.erase k, ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) =
      -(∑ i ∈ Finset.univ.erase k, ∫ x, g i x * φ x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := hpartial i (Finset.mem_erase.mp hi).1 φ hφ hs hφΩ
    linarith
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i => ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) (Finset.mem_univ k)
  rw [herase, he] at hsplit
  have hprod (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (-f x - ∑ i ∈ Finset.univ.erase k, g i x) * φ x =
        -(f x * φ x) - ∑ i ∈ Finset.univ.erase k, g i x * φ x := by
    rw [sub_mul, neg_mul, Finset.sum_mul]
  simp_rw [hprod]
  have hsφ : Integrable (fun x => ∑ i ∈ Finset.univ.erase k, g i x * φ x) :=
    integrable_finsetSum _ (fun i _ => hgφ i)
  have hI : (∫ x, -(f x * φ x) - ∑ i ∈ Finset.univ.erase k, g i x * φ x) =
      (∫ x, -(f x * φ x)) - ∫ x, ∑ i ∈ Finset.univ.erase k, g i x * φ x :=
    integral_sub (μ := volume) (f := fun x => -(f x * φ x))
      (g := fun x => ∑ i ∈ Finset.univ.erase k, g i x * φ x) hfφ.neg hsφ
  rw [hI, integral_neg, integral_finsetSum _ (fun i _ => hgφ i)]
  linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Division
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Dividing a weak scalar flux by a smooth nowhere-zero coefficient.
This is the final algebraic step in normal-derivative recovery. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem weak_division_identity
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (w : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (a u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hprod : ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, v x * φ x) = -(∫ x, (a x * u x) * fderiv ℝ φ x w)) :
    ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, ((v x - fderiv ℝ a x w * u x) / a x) * φ x) =
        -(∫ x, u x * fderiv ℝ φ x w) := by
  intro φ hφ hs hφΩ
  let ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => φ x / a x
  have hψ : ContDiff ℝ ∞ ψ := hφ.div ha hane
  have hsψ : HasCompactSupport ψ := by
    change HasCompactSupport (fun x => φ x * (a x)⁻¹)
    exact hs.mul_right
  have hψΩ : tsupport ψ ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hφΩ
    change tsupport (fun x => φ x * (a x)⁻¹) ⊆ tsupport φ
    exact tsupport_mul_subset_left
  have haψ : (fun x => a x * ψ x) = φ := by
    funext x
    dsimp [ψ]
    field_simp [hane x]
  have hD (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ φ x w = fderiv ℝ a x w * ψ x + a x * fderiv ℝ ψ x w := by
    have h := ((ha.differentiable (by simp) x).hasFDerivAt.mul
      (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => a y * ψ y) x = _ at h
    rw [haψ] at h
    have hh := congrArg (fun L => L w) h
    simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, add_comm, mul_comm] using hh
  have hflux (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (a x * u x) * fderiv ℝ ψ x w =
        u x * fderiv ℝ φ x w - u x * (fderiv ℝ a x w * ψ x) := by
    rw [hD]
    ring
  have htest : ContDiff ℝ ∞ (fun x => fderiv ℝ a x w * ψ x) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative ha (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) w).mul hψ
  have hstest : HasCompactSupport (fun x => fderiv ℝ a x w * ψ x) := hsψ.mul_left
  have hi1 : Integrable (fun x => u x * fderiv ℝ φ x w) :=
    hu.integrable_mul ((OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) w).memLp_of_hasCompactSupport (p := 2)
      (hs.fderiv_apply ℝ w))
  have hi2 : Integrable (fun x => u x * (fderiv ℝ a x w * ψ x)) :=
    hu.integrable_mul (htest.continuous.memLp_of_hasCompactSupport (p := 2) hstest)
  have hi3 : Integrable (fun x => v x * ψ x) :=
    hv.integrable_mul (hψ.continuous.memLp_of_hasCompactSupport (p := 2) hsψ)
  have he := hprod ψ hψ hsψ hψΩ
  simp_rw [hflux] at he
  rw [integral_sub hi1 hi2] at he
  have hleft (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      ((v x - fderiv ℝ a x w * u x) / a x) * φ x =
        v x * ψ x - u x * (fderiv ℝ a x w * ψ x) := by
    dsimp [ψ]
    ring
  simp_rw [hleft]
  rw [integral_sub hi3 hi2]
  linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_TestSmoothing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth approximation of compactly supported C¹ tests, including their
actual directional derivatives.  These lemmas use normalized convolution,
not an assumed density principle. -/

noncomputable section
open Set Filter _root_.MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace OAI.Analysis.PDE.Weak

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem testBump_radius_tendsto :
    Tendsto (fun n => (testBump (X := X) n).rOut) atTop (𝓝 0) := by
  simpa only [testBump] using tendsto_one_div_add_atTop_nhds_zero_nat

variable (μ : Measure X) [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
theorem smoothTestApprox_contDiff {φ : X → F} (hφ : Continuous φ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothTestApprox μ φ n) :=
  (testBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (testBump n).contDiff_normed hφ.locallyIntegrable

theorem smoothTestApprox_tendsto {φ : X → F} (hφ : Continuous φ) (x : X) :
    Tendsto (fun n => smoothTestApprox μ φ n x) atTop (𝓝 (φ x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous testBump_radius_tendsto hφ x

omit [CompleteSpace F] in
theorem smoothTestApprox_derivative {φ : X → F} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (n : ℕ) (x w : X) :
    fderiv ℝ (smoothTestApprox μ φ n) x w =
      smoothTestApprox μ (fun y => fderiv ℝ φ y w) n x := by
  unfold smoothTestApprox
  rw [(hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((testBump n).contDiff_normed (μ := μ) (n := 1)).continuous.locallyIntegrable hφ x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ)
    ((testBump n).contDiff_normed (μ := μ) (n := 1)).continuous.locallyIntegrable (hs.fderiv ℝ)
    (hφ.continuous_fderiv one_ne_zero) x w

theorem smoothTestApprox_derivative_tendsto {φ : X → F} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (x w : X) :
    Tendsto (fun n => fderiv ℝ (smoothTestApprox μ φ n) x w) atTop
      (𝓝 (fderiv ℝ φ x w)) := by
  simp_rw [smoothTestApprox_derivative μ hφ hs]
  exact smoothTestApprox_tendsto μ
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) x

theorem smoothTestApprox_norm_le {φ : X → F} (hφ : Continuous φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (n : ℕ) (x : X) :
    ‖smoothTestApprox μ φ n x‖ ≤ 3 * B := by
  have hd : dist (smoothTestApprox μ φ n x) (φ x) ≤ 2 * B := by
    apply (testBump n).dist_normed_convolution_le hφ.aestronglyMeasurable
    intro y _
    calc
      dist (φ y) (φ x) ≤ ‖φ y‖ + ‖φ x‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * B := by linarith [hB y, hB x]
  calc
    ‖smoothTestApprox μ φ n x‖ ≤ dist (smoothTestApprox μ φ n x) (φ x) + ‖φ x‖ :=
      by simpa only [dist_zero_right] using dist_triangle (smoothTestApprox μ φ n x) (φ x) 0
    _ ≤ 3 * B := by linarith [hB x]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_TestDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A compactly supported C¹ test can be used in a distributional identity
initially known only for smooth compactly supported tests. -/

noncomputable section
open Set Filter _root_.MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_compact_test_cutoff {Ω K : Set X} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      ∀ x ∈ K, η x = 1 := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : X)
  let U := Ω ∩ Metric.ball (0 : X) R
  have hU : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hKU : K ⊆ U := fun x hx => ⟨hKΩ hx, hKR hx⟩
  obtain ⟨η, hη, _, hone, hzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hK hU hKU (k := ⊤)
  have hsU : tsupport η ⊆ U := by
    intro x hx
    by_contra hnot
    exact ((notMem_tsupport_iff_eventuallyEq).2 (hzero x hnot)) hx
  refine ⟨η, hη, ?_, fun x hx => (hsU hx).1, fun x hx => (hone x hx).self_of_nhds⟩
  exact (isCompact_closedBall (0 : X) R).of_isClosed_subset (isClosed_tsupport η)
    (fun x hx => Metric.ball_subset_closedBall (hsU hx).2)

variable (μ : Measure X) [μ.IsAddHaarMeasure]

theorem smooth_test_identity_extends_c1
    {Ω : Set X} (hΩ : IsOpen Ω) (u g : X → ℝ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (w : X)
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ))
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsΩ : tsupport φ ⊆ Ω) :
    (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ) := by
  obtain ⟨η, hη, hsη, hηΩ, hone⟩ := exists_compact_test_cutoff hΩ hs.isCompact hsΩ
  have hηφ : (fun x => η x * φ x) = φ := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  let ψ : ℕ → X → ℝ := fun n x => η x * smoothTestApprox μ φ n x
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    hη.mul (smoothTestApprox_contDiff μ hφ.continuous n)
  have hsψ (n : ℕ) : HasCompactSupport (ψ n) := hsη.mul_right
  have hψΩ (n : ℕ) : tsupport (ψ n) ⊆ Ω :=
    (tsupport_mul_subset_left).trans hηΩ
  have hψt (x : X) : Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
    have h := (tendsto_const_nhds (x := η x)).mul (smoothTestApprox_tendsto μ hφ.continuous x)
    have he : η x * φ x = φ x := congrFun hηφ x
    simpa only [ψ, he] using h
  have hDψ (n : ℕ) (x : X) : fderiv ℝ (ψ n) x w =
      η x * fderiv ℝ (smoothTestApprox μ φ n) x w +
        fderiv ℝ η x w * smoothTestApprox μ φ n x := by
    have h := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      ((smoothTestApprox_contDiff μ hφ.continuous n).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt).fderiv
    have hh := congrArg (fun L => L w) h
    change fderiv ℝ (ψ n) x w = _ at hh
    simpa only [ψ, add_apply, smul_apply, smul_eq_mul, mul_comm] using hh
  have hDηφ (x : X) : fderiv ℝ φ x w = η x * fderiv ℝ φ x w + fderiv ℝ η x w * φ x := by
    have h := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => η y * φ y) x = _ at h
    rw [hηφ] at h
    have hh := congrArg (fun L => L w) h
    simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm] using hh
  have hDψt (x : X) : Tendsto (fun n => fderiv ℝ (ψ n) x w) atTop (𝓝 (fderiv ℝ φ x w)) := by
    simp_rw [hDψ]
    have h := ((tendsto_const_nhds (x := η x)).mul (smoothTestApprox_derivative_tendsto μ hφ hs x w)).add
      ((tendsto_const_nhds (x := fderiv ℝ η x w)).mul (smoothTestApprox_tendsto μ hφ.continuous x))
    rwa [← hDηφ x] at h
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  have hDφ : Continuous (fun x => fderiv ℝ φ x w) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨D, hD⟩ := (hs.fderiv_apply ℝ w).exists_bound_of_continuous hDφ
  have hη2 : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport hsη
  have hDη2 : MemLp (fun x => fderiv ℝ η x w) 2 μ :=
    ((hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.memLp_of_hasCompactSupport (hsη.fderiv_apply ℝ w)
  have hL : Tendsto (fun n => ∫ x, g x * ψ n x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * (‖η x‖ * (3 * B)))
    · intro n
      exact hg.aestronglyMeasurable.mul (hψ n).continuous.aestronglyMeasurable
    · exact hg.norm.integrable_mul (hη2.norm.mul_const _)
    · intro n
      filter_upwards with x
      simp only [ψ, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (smoothTestApprox_norm_le μ hφ.continuous hB n x) (norm_nonneg _)) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hψt x)
  have hR : Tendsto (fun n => ∫ x, u x * fderiv ℝ (ψ n) x w ∂μ) atTop
      (𝓝 (∫ x, u x * fderiv ℝ φ x w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => ‖u x‖ * (‖η x‖ * (3 * D) + ‖fderiv ℝ η x w‖ * (3 * B)))
    · intro n
      exact hu.aestronglyMeasurable.mul
        ((((hψ n).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 (ψ n)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    · exact hu.norm.integrable_mul ((hη2.norm.mul_const _).add (hDη2.norm.mul_const _))
    · intro n
      filter_upwards with x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [hDψ]
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [smoothTestApprox_derivative μ hφ hs]
        exact smoothTestApprox_norm_le μ hDφ hD n x
      · exact mul_le_mul_of_nonneg_left
          (smoothTestApprox_norm_le μ hφ.continuous hB n x) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hDψt x)
  exact tendsto_nhds_unique hL (hR.neg.congr (fun n => (hweak (ψ n) (hψ n) (hsψ n) (hψΩ n)).symm))

theorem hasWeakDirectionalDerivativeOn_of_smooth
    {Ω : Set X} (hΩ : IsOpen Ω) (u g : X → ℝ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (w : X)
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ)) :
    HasWeakDirectionalDerivativeOn μ Ω w u g := by
  intro φ hφ hs hsub
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    smooth_test_identity_extends_c1 μ hΩ u g hu hg w hweak φ hφ hs hsub

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
theorem tsupport_operator_apply_subset (A : X → E →L[ℝ] F) (φ : X → E) :
    tsupport (fun x ↦ A x (φ x)) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hnot
  apply hx
  change A x (φ x) = 0
  rw [image_eq_zero_of_notMem_tsupport hnot, map_zero]

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
theorem hasCompactSupport_operator_apply (A : X → E →L[ℝ] F) {φ : X → E}
    (hs : HasCompactSupport φ) : HasCompactSupport (fun x ↦ A x (φ x)) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_operator_apply_subset A φ)

omit [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace E] in
theorem integrable_inner_compact_test (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (u : Lp E 2 μ) {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (u x) (φ x)) μ := by
  have hp : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hs
  apply (L2.integrable_inner (𝕜 := ℝ) u (hp.toLp φ)).congr
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]

omit [SecondCountableTopology X] in
/-- The genuine local distributional product rule for a C¹ operator field.
No global bounds on the coefficient or its derivative are required:
all products in the proof are tested on compact support. -/
theorem HasWeakDirectionalDerivativeOn.operator_apply
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hsub
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsub : tsupport B ⊆ Ω := (tsupport_operator_apply_subset _ φ).trans hsub
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D :=
    hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := by
    exact ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith

omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.operator_apply_memLp
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    {u g : X → E} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  have hd' : HasWeakDirectionalDerivativeOn μ Ω v (hu.toLp u) (hg.toLp g) := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hd
    · filter_upwards [hu.coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [hg.coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ
    (hd'.operator_apply μ A hA (hu.toLp u) (hg.toLp g))
  · filter_upwards [hu.coeFn_toLp] with x hx
    exact fun _ ↦ congrArg (A x) hx
  · filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    intro _
    rw [hx, hy]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_NormalComponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Mixed distributional derivatives recover the normal derivatives of
the tangential components of an H¹ gradient. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem HasWeakDirectionalDerivativeOn.scalar_component
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hd : HasWeakDirectionalDerivativeOn volume Ω v u g) (j : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume Ω v (fun x => u x j) (fun x => g x j) := by
  intro φ hφ hs hΩ
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hd.component j φ hφ hs hΩ

theorem H1Zero.mixed_weak_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (i k : Fin (m + 1))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hg : MemLp g 2 volume)
    (hd : HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 g) :
    HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => p.2 x i) (fun x => g x k) := by
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _
    (memLp_cell_component (Lp.memLp p.2) i) (memLp_cell_component hg k)
  intro φ hφ hs hsub
  have he := hd.component k φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub
  rw [OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_pairing hp i k φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs] at he
  exact he

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.scalar_mul
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {Ω : Set X} {w : X}
    (a : X → ℝ) (ha : ContDiff ℝ 1 a) {u g : X → ℝ}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => a x * u x)
      (fun x => a x * g x + fderiv ℝ a x w * u x) := by
  let A : X → ℝ →L[ℝ] ℝ := fun x => a x • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ 1 A := ha.smul contDiff_const
  have hDA (x : X) : fderiv ℝ A x w = fderiv ℝ a x w • ContinuousLinearMap.id ℝ ℝ := by
    exact congrArg (fun L => L w)
      ((ha.differentiable one_ne_zero x).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv
  have he := hd.operator_apply_memLp μ A hA hu hg
  simpa only [hDA, A, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Scalar L² distributional algebra used in recovering the normal
second derivative from the divergence-form equation. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
theorem memLp_bounded_scalar_mul {a u : X → ℝ} (ha : Continuous a)
    (hu : MemLp u 2 μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x => a x * u x) 2 μ := by
  apply hu.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with x
  change ‖a x * u x‖ ≤ C * ‖u x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

omit [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivativeOn.scalar_identity
    {Ω : Set X} {w : X} {u g : X → ℝ}
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g)
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hd φ hφ hs hsub

omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.scalar_sub
    {Ω : Set X} {w : X} {u v g h : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g)
    (he : HasWeakDirectionalDerivativeOn μ Ω w v h) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => u x - v x) (fun x => g x - h x) := by
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  have hDφ2 : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ w)
  have hd' := hd.scalar_identity μ φ hφ hs hsub
  have he' := he.scalar_identity μ φ hφ hs hsub
  have hl : (∫ x, (g x - h x) * φ x ∂μ) =
      (∫ x, g x * φ x ∂μ) - ∫ x, h x * φ x ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub (hg.integrable_mul hφ2) (hh.integrable_mul hφ2)
  have hr : (∫ x, (u x - v x) * fderiv ℝ φ x w ∂μ) =
      (∫ x, u x * fderiv ℝ φ x w ∂μ) - ∫ x, v x * fderiv ℝ φ x w ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub (hu.integrable_mul hDφ2) (hv.integrable_mul hDφ2)
  have hf : (∫ x, (g x - h x) * φ x ∂μ) = -(∫ x, (u x - v x) * fderiv ℝ φ x w ∂μ) := by
    rw [hl, hr, hd', he']
    ring
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hf

omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.scalar_finset_sum
    {ι : Type*} (s : Finset ι) {Ω : Set X} {w : X} (u g : ι → X → ℝ)
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (hd : ∀ i ∈ s, HasWeakDirectionalDerivativeOn μ Ω w (u i) (g i)) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, g i x) := by
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  have hDφ2 : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ w)
  have he : (∫ x, (∑ i ∈ s, g i x) * φ x ∂μ) =
      -(∫ x, (∑ i ∈ s, u i x) * fderiv ℝ φ x w ∂μ) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum s (f := fun i x => g i x * φ x) (fun i hi => (hg i hi).integrable_mul hφ2),
      integral_finsetSum s (f := fun i x => u i x * fderiv ℝ φ x w)
        (fun i hi => (hu i hi).integrable_mul hDφ2), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => (hd i hi).scalar_identity μ φ hφ hs hsub)
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Recovering a genuine L² normal derivative by the divergence equation,
the known off-diagonal derivative, and the positive normal coefficient. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem normal_recovery_of_flux_decomposition
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ht : ∀ i, MemLp (t i) 2 volume)
    (hpartial : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1)
      (fun x => H x i) (t i))
    (a u K v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hK : MemLp K 2 volume) (hv : MemLp v 2 volume)
    (hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K v)
    (hdecomp : ∀ x, H x k = a x * u x + K x)
    {M N : ℝ} (hDa : ∀ x, ‖fderiv ℝ a x (Pi.single k 1)‖ ≤ M)
    (hInv : ∀ x, ‖(a x)⁻¹‖ ≤ N) :
    ∃ g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, MemLp g 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) u g := by
  let q : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => -f x - ∑ i ∈ Finset.univ.erase k, t i x
  obtain ⟨hq, hqweak⟩ := hweak.normal_flux_derivative hH hf k t ht (by
    intro i hi φ hφ hs hsub
    exact (hpartial i hi).scalar_identity volume φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub)
  have hDq : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => H x k) q :=
    hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _ (memLp_cell_component hH k) hq _ hqweak
  have hsub := hDq.scalar_sub volume (memLp_cell_component hH k) hK hq hv hDK
  have hau : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => a x * u x) (fun x => q x - v x) := by
    apply hsub.congr_on volume
    · filter_upwards with x
      intro _
      rw [hdecomp]
      ring
    · filter_upwards with x
      intro _
      rfl
  let g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
  have hDac : Continuous (fun x => fderiv ℝ a x (Pi.single k 1)) :=
    ((ha.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnum : MemLp (fun x => q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) 2 volume :=
    (hq.sub hv).sub (memLp_bounded_scalar_mul volume hDac hu hDa)
  have hg : MemLp g 2 volume := by
    have h := memLp_bounded_scalar_mul volume (ha.continuous.inv₀ hane) hnum hInv
    simpa only [g, div_eq_mul_inv, Pi.inv_apply, mul_comm] using h
  refine ⟨g, hg, ?_⟩
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ u g hu hg
  exact weak_division_identity (Pi.single k 1) a u (fun x => q x - v x) ha hane hu (hq.sub hv)
    (fun φ hφ hs hsub => hau.scalar_identity volume φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalDiagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The missing diagonal Hessian derivative is recovered from the actual
divergence equation and the tangential derivatives of the H¹ gradient. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem H1Zero.normal_diagonal_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    ∃ G : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => p.2 x k) G := by
  have hU (j) : MemLp (fun x => p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hG (i j) : MemLp (fun x => g i x j) 2 volume := memLp_cell_component (hg i) j
  have hDa (i j l) : Continuous (fun x => fderiv ℝ (a i j) x (Pi.single l 1)) :=
    (((ha i j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 (a i j)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hprod (i j) : MemLp (fun x => a i j x * p.2 x j) 2 volume :=
    memLp_bounded_scalar_mul volume (ha i j).continuous (hU j) (hM i j)
  let t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun i x =>
    ∑ j, (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
  have ht (i) : MemLp (t i) 2 volume := by
    apply memLp_finsetSum
    intro j _
    exact (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
      (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i))
  have hpartial (i) (hi : i ≠ k) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (fun x => H x i) (t i) := by
    have hh := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume Finset.univ
      (fun j x => a i j x * p.2 x j)
      (fun j x => a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
      (fun j _ => hprod i j)
      (fun j _ => (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
        (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i)))
      (fun j _ => ((hd i hi).scalar_component j).scalar_mul volume (a i j)
        ((ha i j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hU j) (hG i j))
    apply hh.congr_on volume
    · filter_upwards with x
      intro _
      exact (hcoef x i).symm
    · filter_upwards with x
      intro _
      rfl
  let K : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k, a k j x * p.2 x j
  let V : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k,
    (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j)
  have hK : MemLp K 2 volume := memLp_finsetSum _ (fun j _ => hprod k j)
  have hV : MemLp V 2 volume := memLp_finsetSum _ (fun j _ =>
    (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
      (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k)))
  have hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K V := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume (Finset.univ.erase k)
    · intro j _
      exact hprod k j
    · intro j _
      exact (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
        (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k))
    · intro j hj
      exact (OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j)
        (hd j (Finset.mem_erase.mp hj).1)).scalar_mul volume (a k j)
          ((ha k j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hU j) (hG j k)
  apply normal_recovery_of_flux_decomposition hΩ hweak hH hf k t ht hpartial
    (a k k) (fun x => p.2 x k) K V (ha k k)
    (fun x => ne_of_gt (hlam.trans_le (hpos x))) (hU k) hK hV hDK
  · intro x
    rw [hcoef]
    exact (Finset.sum_erase_add Finset.univ (fun j => a k j x * p.2 x j)
      (Finset.mem_univ k)).symm.trans (add_comm _ _)
  · exact hD k k k
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlam.trans_le (hpos x)))]
    exact inv_anti₀ hlam (hpos x)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Vector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reassembling scalar distributional derivatives into the actual
Euclidean-valued weak derivative. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem HasWeakDirectionalDerivativeOn.of_scalar_components
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {w : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hd : ∀ j, HasWeakDirectionalDerivativeOn volume Ω w (fun x => u x j) (fun x => g x j)) :
    HasWeakDirectionalDerivativeOn volume Ω w u g := by
  intro φ hφ hs hsub
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let pr (j : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e
  have hpr (j) (z : OAI.Analysis.PDE.Variational.CellVectors m) : pr j z = z j := rfl
  have hc (j) : ContDiff ℝ 1 (fun x => φ x j) := (pr j).contDiff.comp hφ
  have hcs (j) : HasCompactSupport (fun x => φ x j) := hs.comp_left (map_zero (pr j))
  have hcsub (j) : tsupport (fun x => φ x j) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hsub
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp only [hz, PiLp.zero_apply])
  have hDc (j) (x) : fderiv ℝ (fun y => φ y j) x w = (fderiv ℝ φ x w) j := by
    have h := ((pr j).hasFDerivAt.comp x (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    exact congrArg (fun L => L w) h
  have hp2 (j) : MemLp (fun x => φ x j) 2 volume := (hc j).continuous.memLp_of_hasCompactSupport (hcs j)
  have hdp2 (j) : MemLp (fun x => (fderiv ℝ φ x w) j) 2 volume := by
    simp_rw [← hDc]
    exact (((hc j).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hcs j).fderiv_apply ℝ w)
  have hiL (j) : Integrable (fun x => g x j * φ x j) := (memLp_cell_component hg j).integrable_mul (hp2 j)
  have hiR (j) : Integrable (fun x => u x j * (fderiv ℝ φ x w) j) :=
    (memLp_cell_component hu j).integrable_mul (hdp2 j)
  have hinner (v z : OAI.Analysis.PDE.Variational.CellVectors m) : inner ℝ v z = ∑ j, v j * z j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ (f := fun j x => g x j * φ x j) (fun j _ => hiL j),
    integral_finsetSum Finset.univ (f := fun j x => u x j * (fderiv ℝ φ x w) j)
      (fun j _ => hiR j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [hDc] using (hd j).scalar_identity volume (fun x => φ x j) (hc j) (hcs j) (hcsub j)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Full normal weak differentiation of the H¹ gradient, from its
tangential weak derivatives and the elliptic equation. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem H1Zero.normal_gradient_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    ∃ G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m, MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) p.2 G := by
  obtain ⟨G, hG, hGD⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_diagonal_derivative hΩ hp k a ha hlam hM hD hpos
    H hH hcoef f hf hweak g hg hd
  let W : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun x => WithLp.toLp 2 (fun j => if j = k then G x else g j x k)
  have hW : MemLp W 2 volume := by
    apply MemLp.of_eval_piLp
    intro j
    by_cases hj : j = k
    · subst j
      simpa [W] using hG
    · simpa [W, hj] using memLp_cell_component (hg j) k
  refine ⟨W, hW, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.of_scalar_components (Lp.memLp p.2) hW ?_⟩
  intro j
  by_cases hj : j = k
  · subst j
    simpa [W] using hGD
  · simpa [W, hj] using
      OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j) (hd j hj)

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

theorem realOperatorEntry_norm_le (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (i j) :
    ‖realOperatorEntry A i j‖ ≤ ‖A‖ := by
  exact (PiLp.norm_apply_le _ i).trans (by simpa using A.le_opNorm (EuclideanSpace.single j 1))

theorem realOperatorEntry_apply (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i) :
    A v i = ∑ j, realOperatorEntry A i j * v j := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  change pr (∑ j, A (v j • EuclideanSpace.single j 1)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, pr, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, realOperatorEntry, mul_comm]
  rfl

theorem realOperatorEntry_diagonal_lower (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) {lam : ℝ}
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A z) z) (k) :
    lam ≤ realOperatorEntry A k k := by
  simpa [realOperatorEntry, EuclideanSpace.inner_single_right] using hell (EuclideanSpace.single k 1)

theorem contDiff_realOperatorEntry
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (i j) :
    ContDiff ℝ n (fun x => realOperatorEntry (A x) i j) := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact pr.contDiff.comp (hA.clm_apply contDiff_const)

theorem fderiv_realOperatorEntry
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) (i j) (x v : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    fderiv ℝ (fun y => realOperatorEntry (A y) i j) x v =
      realOperatorEntry (fderiv ℝ A x v) i j := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  have h := (pr.hasFDerivAt.comp x
    ((hA.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j 1) x))).fderiv
  change fderiv ℝ (fun y => realOperatorEntry (A y) i j) x = _ at h
  simpa [realOperatorEntry, pr] using congrArg (fun L => L v) h

theorem realOperatorEntry_derivative_norm_le
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) (i j l) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    ‖fderiv ℝ (fun y => realOperatorEntry (A y) i j) x (Pi.single l 1)‖ ≤ ‖fderiv ℝ A x‖ := by
  rw [fderiv_realOperatorEntry A hA]
  exact (realOperatorEntry_norm_le _ i j).trans
    (by simpa [Pi.norm_single] using (fderiv ℝ A x).le_opNorm (Pi.single l 1))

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

theorem differenceH1Pair_smooth (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    differenceH1Pair v h (smoothH1Pair u hu hs) =
      smoothH1Pair (differenceQuotient v h u) (contDiff_differenceQuotient v h hu)
        (hasCompactSupport_differenceQuotient hs v h) := by
  apply Prod.ext
  · change differenceQuotientL2 volume v h
      ((hu.continuous.memLp_of_hasCompactSupport hs).toLp u) = _
    rw [differenceQuotientL2_toLp]
    rfl
  · change differenceQuotientL2 volume v h
      (((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).toLp (OAI.Analysis.PDE.Variational.cellGradient u)) = _
    rw [differenceQuotientL2_toLp]
    apply Lp.ext
    have hg : MemLp (OAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)
    have huc := contDiff_differenceQuotient v h hu
    have hsc := hasCompactSupport_differenceQuotient hs v h
    filter_upwards [(memLp_differenceQuotient volume v h hg).coeFn_toLp,
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (huc.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hsc)).coeFn_toLp] with x hx hy
    exact hx.trans ((cellGradient_differenceQuotient v h (hu.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) x).symm.trans hy.symm)

theorem H1Zero.difference {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (hsub : Ω ⊆ Ω') (hshift : (fun x => x + h • v) ⁻¹' Ω ⊆ Ω') :
    differenceH1Pair v h p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m | differenceH1Pair v h q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (differenceH1Pair v h).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change differenceH1Pair v h (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [differenceH1Pair_smooth]
  apply smoothH1Pair_mem_H1Zero
  exact (tsupport_differenceQuotient_subset u v h).trans
    (union_subset ((preimage_mono hΩ).trans hshift) (hΩ.trans hsub))

theorem H1Zero.tangential_difference
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) {p : H1Pair m}
    (hp : p ∈ H1Zero {x | 0 < ℓ x}) (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (hv : ℓ v = 0) (h : ℝ) :
    differenceH1Pair v h p ∈ H1Zero {x | 0 < ℓ x} := by
  apply OAI.Analysis.PDE.Weak.H1Zero.difference hp v h Subset.rfl
  intro x hx
  simpa only [mem_preimage, Set.mem_ofPred_eq, map_add, map_smul, hv, smul_zero, add_zero] using hx

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Extending the actual distributional equation to all zero-trace H¹
tests, by continuity of the L² pairings and the defining graph closure. -/

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem WeakDivergenceEquation.congr_ae
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H H' : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f f' : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : H =ᵐ[volume] H')
    (hf : f =ᵐ[volume] f') : WeakDivergenceEquation Ω H' f' := by
  intro φ hφ hs hΩ
  calc
    (∫ x, inner ℝ (H' x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) =
        ∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) := by
      apply integral_congr_ae
      filter_upwards [hH] with x hx
      rw [hx]
    _ = ∫ x, f x * φ x := hweak φ hφ hs hΩ
    _ = ∫ x, f' x * φ x := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]

theorem WeakDivergenceEquation.h1Zero_test
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f) {q : H1Pair m} (hq : q ∈ H1Zero Ω) :
    inner ℝ H q.2 = inner ℝ f q.1 := by
  have hc : IsClosed {p : H1Pair m | inner ℝ H p.2 = inner ℝ f p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hq
  rintro p ⟨φ, hφ, hs, hΩ, rfl⟩
  change inner ℝ H (smoothH1Pair φ hφ hs).2 = inner ℝ f (smoothH1Pair φ hφ hs).1
  have hgrad : inner ℝ H (smoothH1Pair φ hφ hs).2 =
      ∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ht : (smoothH1Pair φ hφ hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient φ :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).coeFn_toLp
    filter_upwards [ht] with x hx
    rw [hx]
  have hval : inner ℝ f (smoothH1Pair φ hφ hs).1 = ∫ x, f x * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ht : (smoothH1Pair φ hφ hs).1 =ᵐ[volume] φ :=
      (hφ.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
    filter_upwards [ht] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hgrad, hval]
  exact hweak φ hφ hs hΩ

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_TestEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The discrete integration-by-parts identity for completed, rather than
only smooth, admissible test functions. -/
theorem WeakDivergenceEquation.shifted_h1Zero_test
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) (q : H1Pair m)
    (hq : differenceH1Pair v (-h) q ∈ H1Zero Ω) :
    inner ℝ (differenceQuotientL2 volume v h H) q.2 =
      -inner ℝ f (differenceQuotientL2 volume v (-h) q.1) := by
  have he := hweak.h1Zero_test hq
  change inner ℝ H (differenceQuotientL2 volume v (-h) q.2) =
    inner ℝ f (differenceQuotientL2 volume v (-h) q.1) at he
  rw [inner_differenceQuotientL2, he]

/-- The forcing term is uniformly controlled by the gradient of the
completed test, with no reciprocal-step loss. -/
theorem WeakDivergenceEquation.shifted_h1Zero_test_bound
    {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) {q : H1Pair m}
    (hq : q ∈ H1Zero Ω')
    (hback : differenceH1Pair (Pi.single j 1) (-h) q ∈ H1Zero Ω) :
    |inner ℝ (differenceQuotientL2 volume (Pi.single j 1) h H) q.2| ≤
      ‖f‖ * ‖q.2‖ := by
  rw [hweak.shifted_h1Zero_test (Pi.single j 1) h q hback, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hq j (neg_ne_zero.mpr hh)) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coercive algebra after the actual cutoff test is inserted.  The
commutator and the forcing are measured explicitly, not assumed small. -/
theorem coercive_cutoff_energy_bound (A : E →L[ℝ] E) (P U Q R : E)
    {lam Λ F : ℝ} (hlam : 0 < lam) (_ : 0 ≤ Λ) (hF : 0 ≤ F)
    (hA : ‖A‖ ≤ Λ)
    (hell : lam * ‖P‖ ^ 2 ≤ inner ℝ (A P) P)
    (hQ : ‖Q‖ ≤ ‖P‖ + 2 * ‖U‖)
    (heq : |inner ℝ (A P) (P + (2 : ℝ) • U) + inner ℝ R Q| ≤ F * ‖Q‖) :
    ‖P‖ ^ 2 ≤
      ((F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 / lam +
        4 * (F + ‖R‖) * ‖U‖) / lam := by
  have hcross : |inner ℝ (A P) U| ≤ Λ * ‖P‖ * ‖U‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm P).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      (norm_nonneg _))
  have hr := abs_real_inner_le_norm R Q
  have he := (le_abs_self _).trans heq
  have hl := neg_abs_le (inner ℝ R Q)
  have hc := neg_abs_le (inner ℝ (A P) U)
  have hqmul := mul_le_mul_of_nonneg_left hQ (show 0 ≤ F + ‖R‖ by positivity)
  have hmain : lam * ‖P‖ ^ 2 ≤
      (F + ‖R‖ + 2 * Λ * ‖U‖) * ‖P‖ + 2 * (F + ‖R‖) * ‖U‖ := by
    simp only [inner_add_right, real_inner_smul_right] at he
    nlinarith
  have hy := weightedYoung hlam ‖P‖ (F + ‖R‖ + 2 * Λ * ‖U‖)
  apply (le_div_iff₀ hlam).mpr
  have hi : (F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 / lam =
      lam⁻¹ * (F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 := by ring
  rw [hi]
  nlinarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_CutoffTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

omit [NormedSpace ℝ X] in
theorem vectorProductL2_cutoff (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (g : X → E) (hg : Continuous g) {K : ℝ}
    (hK : ∀ x, ‖g x‖ ≤ K) (u : Lp ℝ 2 μ) :
    vectorProductL2 g hg hK (cutoffL2 η hη hM u) =
      cutoffL2 η hη hM (vectorProductL2 g hg hK u) := by
  apply Lp.ext
  filter_upwards [vectorProductL2_ae g hg hK (cutoffL2 η hη hM u),
    cutoffL2_ae η hη hM u, cutoffL2_ae η hη hM (vectorProductL2 g hg hK u),
    vectorProductL2_ae g hg hK u] with x hx hy hz hw
  rw [hx, hy, hz, hw]
  simp [smul_smul]

variable {m : ℕ}

theorem cutoffH1Pair_twice_gradient (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ 1 η) {M K : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK (cutoffH1Pair η hη hM hK p)).2 =
      cutoffL2 η hη.continuous hM
        (cutoffL2 η hη.continuous hM p.2 +
          (2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1) := by
  change cutoffL2 η hη.continuous hM
      (cutoffL2 η hη.continuous hM p.2 +
        vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1) +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK
        (cutoffL2 η hη.continuous hM p.1) = _
  rw [vectorProductL2_cutoff, map_add, map_add, map_smul]
  module

theorem cutoffH1Pair_twice_gradient_norm (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ 1 η) {K : ℝ}
    (hM : ∀ x, |η x| ≤ 1) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) (p : H1Pair m) :
    ‖(cutoffH1Pair η hη hM hK (cutoffH1Pair η hη hM hK p)).2‖ ≤
      ‖cutoffL2 η hη.continuous hM p.2‖ +
        2 * ‖vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1‖ := by
  rw [cutoffH1Pair_twice_gradient]
  calc
    _ ≤ 1 * ‖cutoffL2 η hη.continuous hM p.2 +
        (2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1‖ :=
      norm_cutoffL2_le η hη.continuous hM _
    _ ≤ _ := by
      simpa [norm_smul] using norm_add_le
        (cutoffL2 η hη.continuous hM p.2)
        ((2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1)

/-- The squared-cutoff difference test is admissible, and so is its
backward difference, whenever the actual cutoff and its translate fit. -/
theorem H1Zero.cutoff_difference_test {p : H1Pair m} (hp : p ∈ H1Zero univ)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) {M K : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hsub : tsupport η ⊆ Ω) (hshift : (fun x ↦ x + (-h) • v) ⁻¹' tsupport η ⊆ Ω) :
    let q := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK
      (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (differenceH1Pair v h p))
    q ∈ H1Zero (tsupport η) ∧ differenceH1Pair v (-h) q ∈ H1Zero Ω := by
  dsimp only
  have hd := OAI.Analysis.PDE.Weak.H1Zero.difference hp v h (Subset.rfl) (subset_univ _)
  have hc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hM hK (inter_subset_left : tsupport η ∩ univ ⊆ tsupport η)
  have hcc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hM hK (inter_subset_left : tsupport η ∩ tsupport η ⊆ tsupport η)
  exact ⟨hcc, OAI.Analysis.PDE.Weak.H1Zero.difference hcc v (-h) hsub hshift⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_InteriorEstimate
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

/-- Interior difference-quotient estimate for the actual divergence-form
equation.  All constants are independent of the nonzero difference step. -/
theorem interior_difference_energy_of_admissible
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    {Ωtest : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hadmissible :
      let q := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK
          (differenceH1Pair (Pi.single j 1) h p))
      q ∈ H1Zero Ωtest ∧ differenceH1Pair (Pi.single j 1) (-h) q ∈ H1Zero Ω) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  let T := cutoffL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) (μ := volume) η hη.continuous hηM
  let W := vectorProductL2 (μ := volume) (OAI.Analysis.PDE.Variational.cellGradient η)
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) hηK
  let B := fieldMultiplierCLM (μ := volume) (fun x ↦ A (x + h • v))
    (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hAM (x + h • v))
  let R := fieldMultiplierCLM (differenceQuotient v h A)
    (continuous_differenceQuotient v h hA).aestronglyMeasurable
    (Eventually.of_forall hDA) p.2
  let P := T (differenceQuotientL2 volume v h p.2)
  let U := W (differenceQuotientL2 volume v h p.1)
  let q := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK
    (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK (differenceH1Pair v h p))
  have hq := hadmissible
  have hQ : q.2 = T (P + (2 : ℝ) • U) :=
    cutoffH1Pair_twice_gradient η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK (differenceH1Pair v h p)
  have hQn : ‖q.2‖ ≤ ‖P‖ + 2 * ‖U‖ :=
    cutoffH1Pair_twice_gradient_norm η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK (differenceH1Pair v h p)
  have hBn : ‖B‖ ≤ Λ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hΛ
    intro z
    exact norm_fieldMultiplier_le (fun x ↦ A (x + h • v))
      (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hAM (x + h • v)) z
  have hBe : lam * ‖P‖ ^ 2 ≤ inner ℝ (B P) P :=
    fieldMultiplier_lower_bound _ _ _ (Eventually.of_forall fun x ↦ hell (x + h • v)) P
  have hid : inner ℝ
      (differenceQuotientL2 volume v h
        (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2)) q.2 =
      inner ℝ (B P) (P + (2 : ℝ) • U) + inner ℝ R q.2 := by
    rw [differenceQuotientL2_fieldMultiplier v h A hA hAM hDA, inner_add_left]
    congr 1
    rw [hQ, inner_cutoffL2, cutoffL2_fieldMultiplier]
  have he := hweak.shifted_h1Zero_test_bound j hh hq.1 hq.2
  change |inner ℝ (differenceQuotientL2 volume v h _) q.2| ≤ ‖f‖ * ‖q.2‖ at he
  rw [hid] at he
  have hraw := coercive_cutoff_energy_bound B P U q.2 R hlam hΛ (norm_nonneg f) hBn hBe hQn he
  have hUn : ‖U‖ ≤ K * ‖p.2‖ := by
    exact (norm_vectorProductL2_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j hh) hK0)
  have hRn : ‖R‖ ≤ D * ‖p.2‖ := norm_fieldMultiplier_le (differenceQuotient v h A)
    (continuous_differenceQuotient v h hA).aestronglyMeasurable
    (Eventually.of_forall hDA) p.2
  have hsum : ‖f‖ + ‖R‖ + 2 * Λ * ‖U‖ ≤
      ‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hUn (show 0 ≤ 2 * Λ by positivity)]
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hsum
  have hprod : 4 * (‖f‖ + ‖R‖) * ‖U‖ ≤
      4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖) := by
    exact mul_le_mul (by linarith) hUn (norm_nonneg _)
      (by positivity)
  exact hraw.trans (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hsq hlam.le) hprod) hlam.le)

theorem interior_difference_energy
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ Ω)
    (hshift : (fun x ↦ x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ Ω) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  exact interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hp f hweak η hη hηM hηK j hh hDA
    (OAI.Analysis.PDE.Weak.H1Zero.cutoff_difference_test hp η hη hηM hηK (Pi.single j 1) h hsub hshift)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_TangentialLocalEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual difference-quotient energy estimate through a flat
zero-Dirichlet boundary, in every tangential coordinate direction. -/

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem local_halfspace_tangential_difference_energy
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ U)
    (hshift : (fun x => x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ U) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < ℓ x}) (t := smoothH1Graph univ) _ hp
    rintro q ⟨u, hu, hs, hsu, hq⟩
    exact ⟨u, hu, hs, subset_univ _, hq⟩
  apply interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hpall f hweak η hη hηM hηK j hh hDA (Ωtest := {x | 0 < ℓ x} ∩ tsupport η)
  let q := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK
    (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK
      (differenceH1Pair (Pi.single j 1) h p))
  have hd : differenceH1Pair (Pi.single j 1) h p ∈ H1Zero {x | 0 < ℓ x} :=
    OAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hp _ htangent h
  have hc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hηM hηK
    (show tsupport η ∩ {x | 0 < ℓ x} ⊆ {x | 0 < ℓ x} ∩ tsupport η from
      fun _ hx => ⟨hx.2, hx.1⟩)
  have hq : q ∈ H1Zero ({x | 0 < ℓ x} ∩ tsupport η) :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hηM hηK inter_subset_right
  refine ⟨hq, OAI.Analysis.PDE.Weak.H1Zero.difference hq _ (-h) ?_ ?_⟩
  · exact fun x hx => ⟨hx.1, hsub hx.2⟩
  · intro x hx
    refine ⟨?_, hshift hx.2⟩
    change 0 < ℓ x
    have hpos : 0 < ℓ (x + (-h) • Pi.single j 1) := hx.1
    simpa only [map_add, map_smul, htangent, smul_zero, add_zero] using hpos

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_InteriorGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exists_small_backward_shifts {S Ω : Set X} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsub : S ⊆ Ω) (v : X) (hv : ‖v‖ ≤ 1) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ (∀ n, s n ≠ 0) ∧
      ∀ n, (fun x ↦ x + (-s n) • v) ⁻¹' S ⊆ Ω := by
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_cthickening_subset_open hΩ hsub
  let s : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have hspos : ∀ n, 0 < s n := fun n ↦ div_pos hδ (by positivity)
  have hsbound : ∀ n, s n ≤ δ := by
    intro n
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨s, ?_, fun n ↦ (hspos n).ne', ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa [s, div_eq_mul_inv] using ht
  · intro n x hx
    change x + (-s n) • v ∈ S at hx
    apply hthick
    apply closedBall_subset_cthickening hx δ
    change dist x (x + (-s n) • v) ≤ δ
    simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hspos n)]
    exact (mul_le_mul_of_nonneg_left hv (hspos n).le).trans (by simpa using hsbound n)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_TangentialLocalH2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Genuine boundary H² regularity in tangential directions. The compact
cutoff may cross the flat Dirichlet boundary. -/
theorem local_halfspace_tangential_weak_gradient_derivative
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
     {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) :
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      ‖g‖ ≤ Real.sqrt
        (((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
          4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam) + L * ‖p.2‖ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E] <;> positivity
  apply exists_weakDerivative_of_differenceQuotient_bound volume
    (cutoffL2 η hη.continuous hηM p.2)
    (integrable_cutoffL2 volume η hη.continuous hs hηM p.2) v hs0 hsn
  intro n
  have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
    intro x
    simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
      (fun t _ ↦ hDA _)
  have hηD : ∀ x, |differenceQuotient v (s n) η x| ≤ L := by
    intro x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) v x (hsn n) (fun t _ ↦ hηL _)
  have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
    p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
  have hn : ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ≤ Real.sqrt E := by
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
  exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hηM v (s n) hηD p.2).trans
    (add_le_add hn le_rfl)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Halfspace_LocalH2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Local H² regularity right up to a flat zero-Dirichlet boundary.
Tangential derivatives come from the boundary difference quotient estimate;
the normal derivative is recovered from the equation. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem local_halfspace_gradient_weak_derivatives_on_plateau
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < x k} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) (hone : ∀ x ∈ V, η x = 1) (hVU : V ⊆ U) :
    ∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g := by
  let ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have htan : ∀ j, ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      j ≠ k → HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
    intro j
    by_cases hj : j = k
    · exact ⟨0, fun h => False.elim (h hj)⟩
    · obtain ⟨g, _, hg⟩ := local_halfspace_tangential_weak_gradient_derivative ℓ A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
        hlam hΛ hD hK hAM hDA hell p hp f hU hweak η hη hs hsub hηM hηK hηL j
        (by simp [ℓ, Ne.symm hj])
      exact ⟨g, fun _ => hg⟩
  choose g hg using htan
  let Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := {x | 0 < x k} ∩ V
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const (continuous_apply k)).inter hV
  have hder (j) (hj : j ≠ k) : HasWeakDirectionalDerivativeOn volume Ω (Pi.single j 1) p.2 (g j) :=
    (hg j hj).cutoff_eq_one volume hη.continuous hηM (fun x hx => hone x hx.2)
  let H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m := fun x => A x (p.2 x)
  have hH : MemLp H 2 volume :=
    fieldMultiplier_memLp A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2
  have hweakH : WeakDivergenceEquation Ω H f := by
    have he := hweak.congr_ae
      (fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2)
      Filter.EventuallyEq.rfl
    exact fun φ hφ hs hsub => he φ hφ hs (fun x hx => ⟨(hsub hx).1, hVU (hsub hx).2⟩)
  obtain ⟨G, hG, hGD⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_gradient_derivative hΩ hp k
    (fun i j x => realOperatorEntry (A x) i j)
    (fun i j => contDiff_realOperatorEntry A hA i j) hlam
    (fun i j x => (realOperatorEntry_norm_le (A x) i j).trans (hAM x))
    (fun i j l x => (realOperatorEntry_derivative_norm_le A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i j l x).trans (hDA x))
    (fun x => realOperatorEntry_diagonal_lower (A x) (hell x) k)
    H hH (fun x i => realOperatorEntry_apply (A x) (p.2 x) i) f (Lp.memLp f) hweakH
    (fun j => g j) (fun j => Lp.memLp (g j)) hder
  intro j
  by_cases hj : j = k
  · subst j
    refine ⟨hG.toLp G, ?_⟩
    apply hGD.congr_on volume (Eventually.of_forall (fun _ _ => rfl))
    filter_upwards [hG.coeFn_toLp] with x hx
    exact fun _ => hx.symm
  · exact ⟨g j, hder j hj⟩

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

theorem isClosed_h1ZeroHilbertSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    IsClosed (h1ZeroHilbertSubmodule Ω : Set (H1Hilbert m)) :=
  (smoothH1Submodule Ω).isClosed_topologicalClosure.preimage h1HilbertEquiv.continuous

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SubspaceCompactness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

/-- Bounded sequences in an actual closed Hilbert subspace have a limit
in that same subspace preserving every convergent linear pairing. -/
theorem exists_weak_limit_in_submodule {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Submodule ℝ H) (hS : IsClosed (S : Set H))
    (u : ℕ → H) (hu : ∀ n, u n ∈ S) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : H, g ∈ S ∧ ‖g‖ ≤ C ∧ ∀ (φ : H →L[ℝ] ℝ) (l : ℝ),
      Tendsto (fun n ↦ φ (u n)) atTop (𝓝 l) → φ g = l := by
  let : CompleteSpace S := hS.completeSpace_coe
  let us : ℕ → S := fun n ↦ ⟨u n, hu n⟩
  obtain ⟨gs, hgs, hlimit⟩ := exists_weak_limit_preserving_scalar_limits us hC
  refine ⟨gs, gs.property, hgs, ?_⟩
  intro φ l hl
  let φs : S →L[ℝ] ℝ := φ.comp S.subtypeL
  let v : S := (toDual ℝ S).symm φs
  have hv (w : S) : inner ℝ w v = φs w := by
    rw [real_inner_comm]
    change toDual ℝ S v w = φs w
    simp [v]
  have he := hlimit v l (by simpa [hv, φs, us] using hl)
  simpa [hv, φs] using he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_H1Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Difference quotients bounded in the actual H¹ graph have a derivative
which remains in the same zero-boundary graph closure. Both components are
identified by integration against compactly supported test functions. -/
theorem exists_H1_derivative_of_difference_bounds
    (p : H1Pair m) (hp0 : Integrable (p.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ))
    (hp1 : Integrable (p.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m))
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hadm : ∀ n, differenceH1Pair v (s n) p ∈ H1Zero Ω)
    {C0 C1 : ℝ}
    (h0 : ∀ n, ‖differenceQuotientL2 volume v (s n) p.1‖ ≤ C0)
    (h1 : ∀ n, ‖differenceQuotientL2 volume v (s n) p.2‖ ≤ C1) :
    ∃ q : H1Pair m, q ∈ H1Zero Ω ∧
      HasWeakDirectionalDerivative volume v p.1 q.1 ∧
      HasWeakDirectionalDerivative volume v p.2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ _
  let e : H1Hilbert m ≃L[ℝ] H1Pair m := h1HilbertEquiv
  let u : ℕ → H1Hilbert m := fun n ↦ e.symm (differenceH1Pair v (s n) p)
  have hu (n : ℕ) : u n ∈ h1ZeroHilbertSubmodule Ω := by
    change e (e.symm (differenceH1Pair v (s n) p)) ∈ h1ZeroSubmodule Ω
    rw [e.apply_symm_apply]
    exact hadm n
  have hb (n : ℕ) : ‖u n‖ ≤ ‖e.symm.toContinuousLinearMap‖ * max C0 C1 := by
    refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change max ‖differenceQuotientL2 volume v (s n) p.1‖
      ‖differenceQuotientL2 volume v (s n) p.2‖ ≤ max C0 C1
    exact max_le_max (h0 n) (h1 n)
  obtain ⟨g, hg, -, hlimit⟩ := exists_weak_limit_in_submodule
    (h1ZeroHilbertSubmodule Ω) (isClosed_h1ZeroHilbertSubmodule Ω) u hu hb
  refine ⟨e g, hg, ?_, ?_⟩
  · apply hasWeakDerivative_of_difference_limits volume p.1 (e g).1 hp0 v hs hs0
    intro w l hl
    let φ : H1Hilbert m →L[ℝ] ℝ := (innerSL ℝ w).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap)
    have hφ (n : ℕ) : φ (u n) = inner ℝ (differenceQuotientL2 volume v (s n) p.1) w := by
      change inner ℝ w (e (e.symm (differenceH1Pair v (s n) p))).1 = _
      rw [e.apply_symm_apply]
      exact real_inner_comm _ _
    have he := hlimit φ l (by simpa only [hφ] using hl)
    change inner ℝ w (e g).1 = l at he
    simpa only [real_inner_comm] using he
  · apply hasWeakDerivative_of_difference_limits volume p.2 (e g).2 hp1 v hs hs0
    intro w l hl
    let φ : H1Hilbert m →L[ℝ] ℝ := (innerSL ℝ w).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap)
    have hφ (n : ℕ) : φ (u n) = inner ℝ (differenceQuotientL2 volume v (s n) p.2) w := by
      change inner ℝ w (e (e.symm (differenceH1Pair v (s n) p))).2 = _
      rw [e.apply_symm_apply]
      exact real_inner_comm _ _
    have he := hlimit φ l (by simpa only [hφ] using hl)
    change inner ℝ w (e g).2 = l at he
    simpa only [real_inner_comm] using he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_VectorDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]

theorem differenceQuotientL2_vectorProduct (g : X → E) (hg : Continuous g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, ‖differenceQuotient v h g x‖ ≤ L) (u : Lp ℝ 2 μ) :
    differenceQuotientL2 μ v h (vectorProductL2 g hg hM u) =
      vectorProductL2 g hg hM (differenceQuotientL2 μ v h u) +
        vectorProductL2 (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
          hL (translateL2 μ (h • v) u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (vectorProductL2_ae g hg hM u)
  filter_upwards [coe_differenceQuotientL2 μ v h (vectorProductL2 g hg hM u),
    vectorProductL2_ae g hg hM u, ht,
    Lp.coeFn_add (vectorProductL2 g hg hM (differenceQuotientL2 μ v h u))
      (vectorProductL2 (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
        hL (translateL2 μ (h • v) u)),
    vectorProductL2_ae g hg hM (differenceQuotientL2 μ v h u),
    vectorProductL2_ae (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
      hL (translateL2 μ (h • v) u), coe_differenceQuotientL2 μ v h u,
    coe_translateL2 μ (h • v) u] with x hx hy hz hw ha hb hc hd
  rw [hx, hw]
  simp only [Pi.add_apply, ha, hb, hc, hd, differenceQuotient, hy, hz]
  module

theorem norm_differenceQuotientL2_vectorProduct_le
    (g : X → E) (hg : Continuous g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, ‖differenceQuotient v h g x‖ ≤ L) (u : Lp ℝ 2 μ) :
    ‖differenceQuotientL2 μ v h (vectorProductL2 g hg hM u)‖ ≤
      M * ‖differenceQuotientL2 μ v h u‖ + L * ‖u‖ := by
  rw [differenceQuotientL2_vectorProduct μ g hg hM v h hL u]
  have hb := norm_vectorProductL2_le (differenceQuotient v h g)
    (continuous_differenceQuotient v h hg) hL (translateL2 μ (h • v) u)
  rw [norm_translateL2] at hb
  exact (norm_add_le _ _).trans
    (add_le_add (norm_vectorProductL2_le g hg hM _) hb)

variable [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ X] [μ.IsAddRightInvariant] in
theorem integrable_vectorProductL2 (g : X → E) (hg : Continuous g)
    (hs : HasCompactSupport g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    Integrable (vectorProductL2 g hg hM u : X → E) μ := by
  have hu : IntegrableOn (vectorProductL2 g hg hM u : X → E) (tsupport g) μ := by
    have : IsFiniteMeasure (μ.restrict (tsupport g)) :=
      ⟨by simpa using hs.isCompact.measure_lt_top (μ := μ)⟩
    exact ((Lp.memLp (vectorProductL2 g hg hM u)).restrict (tsupport g)).integrable (by norm_num)
  have he : (vectorProductL2 g hg hM u : X → E) =ᵐ[μ]
      (tsupport g).indicator (vectorProductL2 g hg hM u : X → E) := by
    filter_upwards [vectorProductL2_ae g hg hM u] with x hx
    by_cases hxs : x ∈ tsupport g
    · simp [hxs]
    · rw [indicator_of_notMem hxs, hx, image_eq_zero_of_notMem_tsupport hxs, smul_zero]
  exact (hu.integrable_indicator isClosed_closure.measurableSet).congr he.symm

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_TangentialH1Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The localized energy bound controls the whole differentiated H¹
graph, including the terms in which a derivative hits the cutoff. -/
theorem exists_H1_tangential_derivative_cutoff
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {M K L J C : ℝ} (hM : ∀ x, |η x| ≤ M)
    (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hL : ∀ n x, |differenceQuotient (Pi.single j 1) (s n) η x| ≤ L)
    (hJ : ∀ n x, ‖differenceQuotient (Pi.single j 1) (s n) (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J)
    (hC : ∀ n, ‖cutoffL2 η hη.continuous hM
      (differenceQuotientL2 volume (Pi.single j 1) (s n) p.2)‖ ≤ C) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p).2 q.2 := by
  let pη := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p
  have hpη : pη ∈ H1Zero {x | 0 < ℓ x} :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hM hK inter_subset_right
  have hv0 : Integrable (pη.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :=
    integrable_cutoffL2 volume η hη.continuous hηs hM p.1
  have hv1 : Integrable (pη.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) := by
    have ha := integrable_cutoffL2 volume η hη.continuous hηs hM p.2
    have hb := integrable_vectorProductL2 volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))
      (hasCompactSupport_cellGradient hηs) hK p.1
    exact (ha.add hb).congr (Lp.coeFn_add _ _).symm
  apply exists_H1_derivative_of_difference_bounds pη hv0 hv1 (Pi.single j 1) hs hs0
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hpη (Pi.single j 1) htangent (s n))
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference_bound hpη j (hs0 n))
  intro n
  change ‖differenceQuotientL2 volume (Pi.single j 1) (s n)
    (cutoffL2 η hη.continuous hM p.2 +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) hK p.1)‖ ≤
    (C + L * ‖p.2‖) + (K * ‖p.2‖ + J * ‖p.1‖)
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hM
      (Pi.single j 1) (s n) (hL n) p.2).trans (add_le_add (hC n) le_rfl)
  · apply (norm_differenceQuotientL2_vectorProduct_le volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) hK
      (Pi.single j 1) (s n) (hJ n) p.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j (hs0 n))
        ((norm_nonneg _).trans (hK 0))) le_rfl

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_TangentialLocalH1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Tangential derivatives remain in the genuine zero-boundary H¹
completion.  This is the boundary input for differentiating the equation
and iterating higher regularity. -/

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem local_halfspace_tangential_H1_derivative
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
     {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK p).2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  obtain ⟨J, _, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E] <;> positivity
  apply exists_H1_tangential_derivative_cutoff ℓ p hp η hη hs
    hηM hηK j htangent hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) v x (hsn n) (fun t _ => hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (OAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ => hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ => hDA _)
    have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Halfspace_LocalNeighborhood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary H² and zero-trace tangential H¹ representatives on genuine
neighborhoods, with all auxiliary cutoffs and their bounds constructed. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem local_halfspace_H2_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < x k} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g) ∧
      (∀ j : Fin (m + 1), j ≠ k → ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < x k} ∧
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.1 q.1 ∧
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 q.2) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨η, hη, hηrange, hone, hzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall x₀ (r / 2)) (isOpen_ball : IsOpen (ball x₀ r))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  have hηsupp : tsupport η ⊆ ball x₀ r := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x hnot)) hx
  have hs : HasCompactSupport η :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport η) (isBounded_ball.subset hηsupp)
  have hηM : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηrange x).1]
    exact (hηrange x).2
  have hηone : ∀ x ∈ ball x₀ (r / 2), η x = 1 := fun x hx =>
    (hone x (ball_subset_closedBall hx)).eq_of_nhds
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hs).exists_bound_of_continuous
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨L, hL⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)
  refine ⟨ball x₀ (r / 2), isOpen_ball, mem_ball_self (by positivity), (ball_subset_ball (by linarith)).trans hrU, ?_, ?_⟩
  · exact local_halfspace_gradient_weak_derivatives_on_plateau k A hA hlam hΛ hD hK0 hAM hDA hell
      p hp f hU hweak η hη hs (hηsupp.trans hrU) hηM hK hL isOpen_ball hηone ((ball_subset_ball (by linarith)).trans hrU)
  · intro j hj
    let ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
    obtain ⟨q, hq, hv, hg⟩ := local_halfspace_tangential_H1_derivative ℓ A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      hlam hΛ hD hK0 hAM hDA hell p hp f hU hweak η hη hs (hηsupp.trans hrU) hηM hK hL j
      (by simp [ℓ, Ne.symm hj])
    have he := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on (ball x₀ (r / 2)) isOpen_ball η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hK hηone p
    refine ⟨q, hq, ?_, ?_⟩
    · apply (hv.on).congr_on volume
      · filter_upwards [he] with x hx
        exact fun hxs => (hx hxs.2).1
      · exact Eventually.of_forall fun _ _ => rfl
    · apply (hg.on).congr_on volume
      · filter_upwards [he] with x hx
        exact fun hxs => (hx hxs.2).2
      · exact Eventually.of_forall fun _ _ => rfl

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalFormula
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Recovering a genuine L² normal derivative by the divergence equation,
the known off-diagonal derivative, and the positive normal coefficient. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem normal_recovery_formula
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ht : ∀ i, MemLp (t i) 2 volume)
    (hpartial : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1)
      (fun x => H x i) (t i))
    (a u K v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hK : MemLp K 2 volume) (hv : MemLp v 2 volume)
    (hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K v)
    (hdecomp : ∀ x, H x k = a x * u x + K x)
    {M N : ℝ} (hDa : ∀ x, ‖fderiv ℝ a x (Pi.single k 1)‖ ≤ M)
    (hInv : ∀ x, ‖(a x)⁻¹‖ ≤ N) :
    let g := fun x => (-f x - ∑ i ∈ Finset.univ.erase k, t i x -
      v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
    MemLp g 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) u g := by
  let q : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => -f x - ∑ i ∈ Finset.univ.erase k, t i x
  obtain ⟨hq, hqweak⟩ := hweak.normal_flux_derivative hH hf k t ht (by
    intro i hi φ hφ hs hsub
    exact (hpartial i hi).scalar_identity volume φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub)
  have hDq : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => H x k) q :=
    hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _ (memLp_cell_component hH k) hq _ hqweak
  have hsub := hDq.scalar_sub volume (memLp_cell_component hH k) hK hq hv hDK
  have hau : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => a x * u x) (fun x => q x - v x) := by
    apply hsub.congr_on volume
    · filter_upwards with x
      intro _
      rw [hdecomp]
      ring
    · filter_upwards with x
      intro _
      rfl
  let g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
  have hDac : Continuous (fun x => fderiv ℝ a x (Pi.single k 1)) :=
    ((ha.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnum : MemLp (fun x => q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) 2 volume :=
    (hq.sub hv).sub (memLp_bounded_scalar_mul volume hDac hu hDa)
  have hg : MemLp g 2 volume := by
    have h := memLp_bounded_scalar_mul volume (ha.continuous.inv₀ hane) hnum hInv
    simpa only [g, div_eq_mul_inv, Pi.inv_apply, mul_comm] using h
  refine ⟨hg, ?_⟩
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ u g hu hg
  exact weak_division_identity (Pi.single k 1) a u (fun x => q x - v x) ha hane hu (hq.sub hv)
    (fun φ hφ hs hsub => hau.scalar_identity volume φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_DiagonalFormula
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The missing diagonal Hessian derivative is recovered from the actual
divergence equation and the tangential derivatives of the H¹ gradient. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem H1Zero.normal_diagonal_formula
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    let G := fun x =>
      (-f x -
        ∑ i ∈ Finset.univ.erase k, ∑ j,
          (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) -
        ∑ j ∈ Finset.univ.erase k,
          (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j) -
        fderiv ℝ (a k k) x (Pi.single k 1) * p.2 x k) / a k k x
    MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => p.2 x k) G := by
  have hU (j) : MemLp (fun x => p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hG (i j) : MemLp (fun x => g i x j) 2 volume := memLp_cell_component (hg i) j
  have hDa (i j l) : Continuous (fun x => fderiv ℝ (a i j) x (Pi.single l 1)) :=
    (((ha i j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 (a i j)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hprod (i j) : MemLp (fun x => a i j x * p.2 x j) 2 volume :=
    memLp_bounded_scalar_mul volume (ha i j).continuous (hU j) (hM i j)
  let t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun i x =>
    ∑ j, (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
  have ht (i) : MemLp (t i) 2 volume := by
    apply memLp_finsetSum
    intro j _
    exact (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
      (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i))
  have hpartial (i) (hi : i ≠ k) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (fun x => H x i) (t i) := by
    have hh := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume Finset.univ
      (fun j x => a i j x * p.2 x j)
      (fun j x => a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
      (fun j _ => hprod i j)
      (fun j _ => (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
        (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i)))
      (fun j _ => ((hd i hi).scalar_component j).scalar_mul volume (a i j)
        ((ha i j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hU j) (hG i j))
    apply hh.congr_on volume
    · filter_upwards with x
      intro _
      exact (hcoef x i).symm
    · filter_upwards with x
      intro _
      rfl
  let K : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k, a k j x * p.2 x j
  let V : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k,
    (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j)
  have hK : MemLp K 2 volume := memLp_finsetSum _ (fun j _ => hprod k j)
  have hV : MemLp V 2 volume := memLp_finsetSum _ (fun j _ =>
    (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
      (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k)))
  have hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K V := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume (Finset.univ.erase k)
    · intro j _
      exact hprod k j
    · intro j _
      exact (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
        (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k))
    · intro j hj
      exact (OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j)
        (hd j (Finset.mem_erase.mp hj).1)).scalar_mul volume (a k j)
          ((ha k j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hU j) (hG j k)
  apply normal_recovery_formula hΩ hweak hH hf k t ht hpartial
    (a k k) (fun x => p.2 x k) K V (ha k k)
    (fun x => ne_of_gt (hlam.trans_le (hpos x))) (hU k) hK hV hDK
  · intro x
    rw [hcoef]
    exact (Finset.sum_erase_add Finset.univ (fun j => a k j x * p.2 x j)
      (Finset.mem_univ k)).symm.trans (add_comm _ _)
  · exact hD k k k
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlam.trans_le (hpos x)))]
    exact inv_anti₀ hlam (hpos x)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_CutoffExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric TopologicalSpace Function _root_.MeasureTheory Module
  ContinuousLinearMap Filter MeasureTheory.Measure Bornology
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compactly supported smooth cutoff with a genuine open plateau.
The ambient norm need not itself be smooth. -/
theorem exists_cutoff_with_open_plateau {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∃ (η : E → ℝ) (U : Set E), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      (∀ y, η y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ U, η y = 1) := by
  obtain ⟨d, hd, hdsub⟩ : ∃ d : ℝ, 0 < d ∧ Euclidean.closedBall x d ⊆ Ω :=
    Euclidean.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let c : ContDiffBump (toEuclidean x) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  let η : E → ℝ := c ∘ toEuclidean
  let U := Euclidean.ball x (d / 2)
  have hs : support η ⊆ Euclidean.ball x d := by
    intro y hy
    have hc : toEuclidean y ∈ support c := by
      simpa only [η, mem_support, comp_apply, Ne] using hy
    rwa [c.support_eq] at hc
  have hts : tsupport η ⊆ Euclidean.closedBall x d := by
    rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
    exact closure_mono hs
  have hc : HasCompactSupport η := by
    apply isCompact_of_isClosed_isBounded isClosed_closure
    exact Euclidean.isCompact_closedBall.isBounded.subset hts
  have hcd : ContDiff ℝ ∞ η := c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  have hone : ∀ y ∈ U, η y = 1 := by
    intro y hy
    apply c.one_of_mem_closedBall
    change dist (toEuclidean y) (toEuclidean x) < d / 2 at hy
    exact hy.le
  refine ⟨η, U, Euclidean.isOpen_ball, ?_, ?_, hcd, hc, hts.trans hdsub, ?_, hone⟩
  · exact Euclidean.mem_ball_self (half_pos hd)
  · intro y hy
    exact hdsub (hts (subset_tsupport η (by
      change η y ≠ 0
      rw [hone y hy]
      norm_num)))
  · intro y
    exact ⟨c.nonneg, c.le_one⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_CoefficientExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem ellipticExtension_eq {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (lam : ℝ) {x : X} (hx : θ x = 1) : ellipticExtension A θ lam x = A x := by
  simp [ellipticExtension, hx]

theorem contDiff_ellipticExtension {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (hA : ContDiff ℝ 1 A) (hθ : ContDiff ℝ 1 θ) (lam : ℝ) :
    ContDiff ℝ 1 (ellipticExtension A θ lam) :=
  (hθ.smul hA).add ((contDiff_const.sub hθ).smul contDiff_const)

omit [NormedSpace ℝ X] in
theorem ellipticExtension_elliptic {A : X → E →L[ℝ] E} {θ : X → ℝ}
    {Ω : Set X} {lam : ℝ} (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hs : tsupport θ ⊆ Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z) :
    ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (ellipticExtension A θ lam x z) z := by
  intro x z
  by_cases hx : θ x = 0
  · simp [ellipticExtension, hx, real_inner_smul_left]
  · have hAx := hell x (hs (subset_tsupport θ hx)) z
    have hm := mul_le_mul_of_nonneg_left hAx (hθ x).1
    simp only [ellipticExtension, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith

theorem ellipticExtension_bounded_C1 [CompleteSpace E] {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (hA : ContDiff ℝ 1 A) (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ) (lam : ℝ) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
      (∀ x, ‖ellipticExtension A θ lam x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (ellipticExtension A θ lam) x‖ ≤ D) := by
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (X →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let C : E →L[ℝ] E := lam • ContinuousLinearMap.id ℝ E
  let B : X → E →L[ℝ] E := fun x ↦ θ x • (A x - C)
  have hB : ContDiff ℝ 1 B := hθ.smul (hA.sub contDiff_const)
  have hBs : HasCompactSupport B := hs.smul_right
  obtain ⟨M, hM⟩ := (hBs.isCompact_range hB.continuous).isBounded.exists_norm_le
  have hDBs : HasCompactSupport (fderiv ℝ B) := hBs.fderiv (𝕜 := ℝ)
  have hDBc : Continuous (fderiv ℝ B) := hB.continuous_fderiv one_ne_zero
  have hDBnorm : Continuous (fun x ↦ ‖fderiv ℝ B x‖) := hDBc.norm
  obtain ⟨D, hD⟩ := (hDBs.norm.isCompact_range hDBnorm).bddAbove
  have hM0 : 0 ≤ M := (norm_nonneg (B 0)).trans (hM _ (mem_range_self 0))
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ B 0)).trans (hD (mem_range_self 0))
  have he : ellipticExtension A θ lam = fun x ↦ C + B x := by
    funext x
    dsimp [ellipticExtension, C, B]
    module
  refine ⟨‖C‖ + M, D, by positivity, hD0, ?_, ?_⟩
  · intro x
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hM _ (mem_range_self x)))
  · intro x
    rw [he]
    have hd := (((hB.differentiable one_ne_zero) x).hasFDerivAt.const_add C).fderiv
    rw [hd]
    exact hD (mem_range_self x)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_H1CutoffDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The localized energy bound controls the whole differentiated H¹
graph, including the terms in which a derivative hits the cutoff. -/
theorem exists_H1_derivative_cutoff_of_weighted_difference_bounds
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {M K L J C : ℝ} (hM : ∀ x, |η x| ≤ M)
    (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hL : ∀ n x, |differenceQuotient (Pi.single j 1) (s n) η x| ≤ L)
    (hJ : ∀ n x, ‖differenceQuotient (Pi.single j 1) (s n) (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J)
    (hC : ∀ n, ‖cutoffL2 η hη.continuous hM
      (differenceQuotientL2 volume (Pi.single j 1) (s n) p.2)‖ ≤ C) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p).2 q.2 := by
  let pη := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK p
  have hpη : pη ∈ H1Zero univ :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hM hK (subset_univ _)
  have hv0 : Integrable (pη.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :=
    integrable_cutoffL2 volume η hη.continuous hηs hM p.1
  have hv1 : Integrable (pη.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) := by
    have ha := integrable_cutoffL2 volume η hη.continuous hηs hM p.2
    have hb := integrable_vectorProductL2 volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))
      (hasCompactSupport_cellGradient hηs) hK p.1
    exact (ha.add hb).congr (Lp.coeFn_add _ _).symm
  apply exists_H1_derivative_of_difference_bounds pη hv0 hv1 (Pi.single j 1) hs hs0
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference hpη _ _ (subset_refl _) (subset_univ _))
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference_bound hpη j (hs0 n))
  intro n
  change ‖differenceQuotientL2 volume (Pi.single j 1) (s n)
    (cutoffL2 η hη.continuous hM p.2 +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) hK p.1)‖ ≤
    (C + L * ‖p.2‖) + (K * ‖p.2‖ + J * ‖p.1‖)
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hM
      (Pi.single j 1) (s n) (hL n) p.2).trans (add_le_add (hC n) le_rfl)
  · apply (norm_differenceQuotientL2_vectorProduct_le volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) hK
      (Pi.single j 1) (s n) (hJ n) p.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j (hs0 n))
        ((norm_nonneg _).trans (hK 0))) le_rfl

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_InteriorH1Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The differentiated local weak solution remains in the actual H¹
completion, not merely in a separately specified weak-derivative space. -/
theorem interior_H1_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L) (hsub : tsupport η ⊆ Ω)
    (j : Fin (m + 1)) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hηK p).2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hΩ hsub v hv.le
  obtain ⟨J, -, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E] <;> positivity
  apply exists_H1_derivative_cutoff_of_weighted_difference_bounds p hp η hη hs
    hηM hηK j hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) v x (hsn n) (fun t _ ↦ hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (OAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ ↦ hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ ↦ hDA _)
    have henergy := interior_difference_energy A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_H1Neighborhood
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

theorem local_H1_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hV : IsOpen V)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθs : HasCompactSupport θ)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hθsub : tsupport θ ⊆ Ω)
    (hθone : ∀ x ∈ U, θ x = 1)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηsub : tsupport η ⊆ U)
    (hηone : ∀ x ∈ V, η x = 1) (j : Fin (m + 1)) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.1 q.1 ∧
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 q.2 := by
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ 1 B := contDiff_ellipticExtension hA (hθ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) lam
  obtain ⟨M, D, hM0, hD0, hBM, hBD⟩ :=
    ellipticExtension_bounded_C1 hA (hθ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hθs lam
  have hBe : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B x z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hweakB : WeakDivergenceEquation U
      (fieldMultiplierCLM B hB.continuous.aestronglyMeasurable (Eventually.of_forall hBM) p.2) f := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hweak hUΩ
    · filter_upwards [fieldMultiplierCLM_ae B hB.continuous.aestronglyMeasurable
        (Eventually.of_forall hBM) p.2] with x hx
      intro hxu
      rw [hx, show B x = A x from ellipticExtension_eq lam (hθone x hxu)]
    · exact Eventually.of_forall fun _ _ ↦ rfl
  obtain ⟨K, hK⟩ := ((hasCompactSupport_cellGradient hηs).isCompact_range
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))).isBounded.exists_norm_le
  have hK' : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K := fun x ↦ hK _ (mem_range_self x)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  obtain ⟨L, hL⟩ := ((hηs.fderiv (𝕜 := ℝ)).isCompact_range
    ((hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hL' : ∀ x, ‖fderiv ℝ η x‖ ≤ L := fun x ↦ hL _ (mem_range_self x)
  obtain ⟨q, hq, hq0, hq1⟩ := interior_H1_derivative B hB hlam hM0 hD0 hK0 hBM hBD hBe
    p hp f hU hweakB η hη hηs hηM hK' hL' hηsub j
  have he := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on V hV η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hK' hηone p
  refine ⟨q, hq, ?_, ?_⟩
  · apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hq0.on
    · filter_upwards [he] with x hx
      exact fun hxs ↦ (hx hxs).1
    · exact Eventually.of_forall fun _ _ ↦ rfl
  · apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hq1.on
    · filter_upwards [he] with x hx
      exact fun hxs ↦ (hx hxs).2
    · exact Eventually.of_forall fun _ _ ↦ rfl

/-- Every first derivative of an actual weak elliptic solution has a
local H¹ representative, with no supplied cutoff or global coefficient bound. -/
theorem interior_H1_derivatives_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∀ j : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.1 q.1 ∧
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 q.2 := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  obtain ⟨η, V, hV, hxV, hVU, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hU hxU
  refine ⟨V, hV, hxV, hVU.trans hUΩ, ?_⟩
  intro j
  exact local_H1_derivative A hA hlam hU hUΩ hV hell p hp f hweak
    θ hθ hθs hθrange hθsub hθone η hη hηs
    (fun y ↦ by rw [abs_of_nonneg (hηrange y).1]; exact (hηrange y).2)
    hηsub hηone j

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]

omit [SecondCountableTopology X] [CompleteSpace E] in
theorem HasWeakDirectionalDerivativeOn.add_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hw : HasWeakDirectionalDerivativeOn μ Ω v w z) :
    HasWeakDirectionalDerivativeOn μ Ω v (u + w : Lp E 2 μ) (g + z : Lp E 2 μ) := by
  have hraw : HasWeakDirectionalDerivativeOn μ Ω v
      (fun x ↦ u x + w x) (fun x ↦ g x + z x) := by
    intro φ hφ hs hsub
    have hD : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDs := hs.fderiv_apply ℝ v
    have hi1 := integrable_inner_compact_test μ g hφ.continuous hs
    have hi2 := integrable_inner_compact_test μ z hφ.continuous hs
    have hi3 := integrable_inner_compact_test μ u hD hDs
    have hi4 := integrable_inner_compact_test μ w hD hDs
    simp_rw [inner_add_left]
    rw [integral_add hi1 hi2, integral_add hi3 hi4, hu φ hφ hs hsub, hw φ hφ hs hsub]
    ring
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hraw
  · filter_upwards [Lp.coeFn_add u w] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_add g z] with x hx
    exact fun _ ↦ hx.symm

omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.neg_Lp
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (-u : Lp E 2 μ) (-g : Lp E 2 μ) := by
  have hraw : HasWeakDirectionalDerivativeOn μ Ω v
      (fun x ↦ -u x) (fun x ↦ -g x) := by
    intro φ hφ hs hsub
    simp_rw [inner_neg_left, integral_neg]
    rw [hu φ hφ hs hsub]
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hraw
  · filter_upwards [Lp.coeFn_neg u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_neg g] with x hx
    exact fun _ ↦ hx.symm

omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.zero_Lp (Ω : Set X) (v : X) :
    HasWeakDirectionalDerivativeOn μ Ω v (0 : Lp E 2 μ) (0 : Lp E 2 μ) := by
  have hz : HasWeakDirectionalDerivativeOn μ Ω v (fun _ : X ↦ (0 : E)) (fun _ ↦ 0) := by
    intro φ hφ hs hsub
    simp
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hz
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm

omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.map_Lp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g) (L : E →L[ℝ] F) :
    HasWeakDirectionalDerivativeOn μ Ω v (L.compLp u) (L.compLp g) := by
  have hr := hu.operator_apply μ (fun _ ↦ L) contDiff_const u g
  have hc (x : X) : fderiv ℝ (fun _ : X ↦ L) x = 0 :=
    (hasFDerivAt_const (c := L) x).fderiv
  have hr' : HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ L (u x)) (fun x ↦ L (g x)) := by
    simpa only [hc, zero_apply, add_zero] using hr
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hr'
  · filter_upwards [L.coeFn_compLp u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [L.coeFn_compLp g] with x hx
    exact fun _ ↦ hx.symm

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Regularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem WeakRegularity.mono_domain {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {k : ℕ} {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hsub : Ω' ⊆ Ω) : WeakRegularity Ω' k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd.mono volume hsub, ih hg⟩

omit [CompleteSpace E] in
theorem WeakRegularity.pred {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω (k + 1) u) : WeakRegularity Ω k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd, ih hg⟩

omit [CompleteSpace E] in
theorem WeakRegularity.congr_on {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = w x) :
    WeakRegularity Ω k w := by
  cases k with
  | zero => trivial
  | succ k =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd.congr_on volume heq (Eventually.of_forall fun _ _ ↦ rfl), hg⟩

omit [CompleteSpace E] in
theorem WeakRegularity.add {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hw : WeakRegularity Ω k w) :
    WeakRegularity Ω k (u + w) := by
  induction k generalizing u w with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    obtain ⟨z, he, hz⟩ := hw i
    exact ⟨g + z, hd.add_Lp volume he, ih hg hz⟩

omit [CompleteSpace E] in
theorem WeakRegularity.neg {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) : WeakRegularity Ω k (-u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨-g, hd.neg_Lp volume, ih hg⟩

omit [CompleteSpace E] in
theorem WeakRegularity.sub {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hw : WeakRegularity Ω k w) :
    WeakRegularity Ω k (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

omit [CompleteSpace E] in
theorem WeakRegularity.zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    WeakRegularity Ω k (0 : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    intro i
    exact ⟨0, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.zero_Lp volume Ω (Pi.single i 1), ih⟩

omit [CompleteSpace E] in
theorem WeakRegularity.finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (u : ι → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hu : ∀ i ∈ s, WeakRegularity Ω k (u i)) : WeakRegularity Ω k (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OAI.Analysis.PDE.Weak.WeakRegularity.zero (E := E) Ω k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)))

theorem WeakRegularity.map
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (L : E →L[ℝ] F) :
    WeakRegularity Ω k (L.compLp u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨L.compLp g, hd.map_Lp volume L, ih hg⟩

theorem H1Regularity.mono_domain {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {k : ℕ} {p : H1Pair m} (hp : H1Regularity Ω k p) (hsub : Ω' ⊆ Ω) :
    H1Regularity Ω' k p := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, hq, hdv, hdg, hr⟩ := hp i
    exact ⟨q, hq, hdv.mono volume hsub, hdg.mono volume hsub, ih hr⟩

theorem H1Regularity.value {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} {p : H1Pair m}
    (hp : H1Regularity Ω k p) : WeakRegularity Ω k p.1 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, hdv, -, hr⟩ := hp i
    exact ⟨q.1, hdv, ih hr⟩

theorem H1Regularity.gradient {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} {p : H1Pair m}
    (hp : H1Regularity Ω k p) : WeakRegularity Ω k p.2 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, -, hdg, hr⟩ := hp i
    exact ⟨q.2, hdg, ih hr⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_RegularityProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Smooth coefficient multiplication preserves every finite order of
actual local weak L² regularity. -/
theorem WeakRegularity.operator_mul
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : SmoothBounded A)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    WeakRegularity Ω k
      (fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi : SmoothBounded (coordinateDerivative A i) := hA.partial i
    obtain ⟨D, hD⟩ := hAi.bound
    let ag := fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := hd.operator_apply volume A (hA.1.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) u g
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.1.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hD)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_RegularityAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A representative-independent interface for the finite weak derivative
hierarchy. All witnesses are genuine global L² functions. -/

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem WeakRegularity.function {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : WeakRegularity Ω k u) :
    FunctionWeakRegularity Ω k u := ⟨u, Eventually.of_forall (fun _ _ => rfl), hu⟩

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.congr_on {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (he : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x) : FunctionWeakRegularity Ω k v := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨U, ?_, hr⟩
  filter_upwards [hU, he] with x hx hy
  exact fun hxs => (hy hxs).symm.trans (hx hxs)

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.toLp {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (hm : MemLp u 2 volume) :
    WeakRegularity Ω k (hm.toLp u) := by
  obtain ⟨U, hU, hr⟩ := hu
  apply hr.congr_on
  filter_upwards [hU, hm.coeFn_toLp] with x hx hy
  exact fun hxs => (hx hxs).symm.trans hy.symm

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.add {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (hv : FunctionWeakRegularity Ω k v) : FunctionWeakRegularity Ω k (fun x => u x + v x) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨V, hV, hs⟩ := hv
  refine ⟨U + V, ?_, hr.add hs⟩
  filter_upwards [hU, hV, Lp.coeFn_add U V] with x hx hy hz
  exact fun hxs => by rw [hx hxs, hy hxs, hz]; rfl

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.neg {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) :
    FunctionWeakRegularity Ω k (fun x => -u x) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨-U, ?_, hr.neg⟩
  filter_upwards [hU, Lp.coeFn_neg U] with x hx hy
  exact fun hxs => by rw [hx hxs, hy]; rfl

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.sub {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (hv : FunctionWeakRegularity Ω k v) : FunctionWeakRegularity Ω k (fun x => u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    FunctionWeakRegularity Ω k (fun _ => (0 : E)) := by
  refine ⟨0, ?_, OAI.Analysis.PDE.Weak.WeakRegularity.zero Ω k⟩
  filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))] with x hx
  exact fun _ => hx.symm

omit [CompleteSpace E] in
theorem FunctionWeakRegularity.finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} (u : ι → OAI.Analysis.PDE.Variational.CellCoordinates m → E)
    (hu : ∀ i ∈ s, FunctionWeakRegularity Ω k (u i)) :
    FunctionWeakRegularity Ω k (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OAI.Analysis.PDE.Weak.FunctionWeakRegularity.zero (E := E) Ω k
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem FunctionWeakRegularity.map {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (L : E →L[ℝ] F) :
    FunctionWeakRegularity Ω k (fun x => L (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨L.compLp U, ?_, hr.map L⟩
  filter_upwards [hU, L.coeFn_compLp U] with x hx hy
  exact fun hxs => (congrArg L (hx hxs)).trans hy.symm

theorem FunctionWeakRegularity.operator_mul {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : SmoothBounded A) :
    FunctionWeakRegularity Ω k (fun x => A x (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨M, hM⟩ := hA.bound
  refine ⟨fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) U, ?_, hr.operator_mul A hA hM⟩
  filter_upwards [hU, fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) U] with x hx hy
  exact fun hxs => (congrArg (A x) (hx hxs)).trans hy.symm

theorem FunctionWeakRegularity.scalar_mul {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : FunctionWeakRegularity Ω k u)
    (a : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : SmoothBounded a) :
    FunctionWeakRegularity Ω k (fun x => a x * u x) := by
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have he := hu.operator_mul (fun x => L (a x)) (ha.map L)
  simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul] using he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_RegularityVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem FunctionWeakRegularity.component {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hu : FunctionWeakRegularity Ω k u)
    (j : Fin (m + 1)) : FunctionWeakRegularity Ω k (fun x => u x j) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact hu.map ((ContinuousLinearMap.proj j).comp e)

theorem FunctionWeakRegularity.of_components {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hu : ∀ j, FunctionWeakRegularity Ω k (fun x => u x j)) :
    FunctionWeakRegularity Ω k u := by
  let L (j : Fin (m + 1)) : ℝ →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)
  have hh := OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum Finset.univ
    (fun j x => L j (u x j)) (fun j _ => (hu j).map (L j))
  apply hh.congr_on
  filter_upwards with x
  intro _
  change (∑ j, u x j • EuclideanSpace.single j 1) = u x
  ext j
  simp [Pi.single_apply]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The equation transfers every finite weak-derivative order from the
tangential Hessian entries to the missing normal entry. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem H1Zero.normal_gradient_regular
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1)) (N : ℕ)
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, SmoothBounded (a i j))
    (hinv : SmoothBounded (fun x => (a k k x)⁻¹))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i))
    (hpreg : FunctionWeakRegularity Ω N p.2) (hfreg : FunctionWeakRegularity Ω N f)
    (hgreg : ∀ i, i ≠ k → FunctionWeakRegularity Ω N (g i)) :
    ∃ G : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) p.2 G ∧
      WeakRegularity Ω N G := by
  let ν : Fin (m+1) := k
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (-f x -
      ∑ i ∈ Finset.univ.erase ν, ∑ j,
        (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) -
      ∑ j ∈ Finset.univ.erase ν,
        (a ν j x * g j x ν + fderiv ℝ (a ν j) x (Pi.single ν 1) * p.2 x j) -
      fderiv ℝ (a ν ν) x (Pi.single ν 1) * p.2 x ν) / a ν ν x
  obtain ⟨hB, hdB⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_diagonal_formula hΩ hp ν a (fun i j => (ha i j).1)
    hlam hM hD hpos H hH hcoef f hf hweak g hg hd
  have hpart (i j l) (hi : i ≠ ν) : FunctionWeakRegularity Ω N (fun x =>
      a i j x * g i x l + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) :=
    ((hgreg i hi).component l |>.scalar_mul (a i j) (ha i j)).add
      ((hpreg.component j).scalar_mul _ ((ha i j).partial i))
  have ht : FunctionWeakRegularity Ω N (fun x => ∑ i ∈ Finset.univ.erase ν, ∑ j,
      (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)) := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro i hi
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro j _
    exact hpart i j j (Finset.mem_erase.mp hi).1
  have hv : FunctionWeakRegularity Ω N (fun x => ∑ j ∈ Finset.univ.erase ν,
      (a ν j x * g j x ν + fderiv ℝ (a ν j) x (Pi.single ν 1) * p.2 x j)) := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro j hj
    exact ((hgreg j (Finset.mem_erase.mp hj).1).component ν |>.scalar_mul (a ν j) (ha ν j)).add
      ((hpreg.component j).scalar_mul _ ((ha ν j).partial ν))
  have hnum := ((hfreg.neg.sub ht).sub hv).sub
    ((hpreg.component ν).scalar_mul _ ((ha ν ν).partial ν))
  have hBreg : FunctionWeakRegularity Ω N B := by
    have hh := hnum.scalar_mul (fun x => (a ν ν x)⁻¹) hinv
    simpa only [B, coordinateDerivative, div_eq_mul_inv, mul_comm] using hh
  let W : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun x => WithLp.toLp 2 (fun j => if j = ν then B x else g j x ν)
  have hW : MemLp W 2 volume := by
    apply MemLp.of_eval_piLp
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W, B, ν] using hB
    · simpa [W, hj] using memLp_cell_component (hg j) ν
  have hWreg : FunctionWeakRegularity Ω N W := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.of_components
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W] using hBreg
    · simpa [W, hj] using (hgreg j hj).component ν
  have hdW : HasWeakDirectionalDerivativeOn volume Ω (Pi.single ν 1) p.2 W := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.of_scalar_components (Lp.memLp p.2) hW
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W, B, ν] using hdB
    · simpa [W, hj] using OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j ν (g j) (hg j) (hd j hj)
  refine ⟨hW.toLp W, ?_, hWreg.toLp hW⟩
  apply hdW.congr_on volume (Eventually.of_forall fun _ _ => rfl)
  filter_upwards [hW.coeFn_toLp] with x hx
  exact fun _ => hx.symm

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_RegularityEntries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem smoothBounded_realOperatorEntry
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    (hA : SmoothBounded A) (i j : Fin (m+1)) :
    SmoothBounded (fun x => realOperatorEntry (A x) i j) := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let ev : (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
    ContinuousLinearMap.apply ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (EuclideanSpace.single j 1)
  exact hA.map (pr.comp ev)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Uniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Uniqueness of genuine scalar weak derivatives on an open set. -/
theorem HasWeakDirectionalDerivativeOn.scalar_unique
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u g h : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdg : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (hdh : HasWeakDirectionalDerivativeOn volume Ω v u h) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x = h x := by
  have hl : LocallyIntegrableOn (fun x => g x - h x) Ω volume :=
    ((hg.sub hh).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
  · filter_upwards [hz] with x hx
    exact fun hxs => sub_eq_zero.mp (hx hxs)
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have eg := hdg.scalar_identity volume φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub
  have eh := hdh.scalar_identity volume φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (μ := volume) (f := fun x => φ x * g x)
    (g := fun x => φ x * h x) (hφ2.integrable_mul hg) (hφ2.integrable_mul hh)]
  have eg' : (∫ x, φ x * g x) = -(∫ x, u x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using eg
  have eh' : (∫ x, φ x * h x) = -(∫ x, u x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using eh
  rw [eg', eh', sub_self]

/-- Componentwise uniqueness gives uniqueness of the full gradient derivative. -/
theorem HasWeakDirectionalDerivativeOn.vector_unique
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u g h : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdg : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (hdh : HasWeakDirectionalDerivativeOn volume Ω v u h) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x = h x := by
  have hc (j : Fin (m + 1)) := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_unique hΩ
    (memLp_cell_component hg j) (memLp_cell_component hh j)
    (hdg.scalar_component j) (hdh.scalar_component j)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  intro hxs
  ext j
  exact hx j hxs

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_DifferentiatedEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem fderiv_cellGradient_comm {φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient φ) x v =
      OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ fderiv ℝ φ y v) x := by
  ext i
  have hi := ((EuclideanSpace.proj i).hasFDerivAt.comp x
    ((contDiff_cellGradient hφ).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt).fderiv
  have he : fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Variational.cellGradient φ y i) x v =
      (fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient φ) x v) i := by
    exact congrArg (fun L ↦ L v) hi
  rw [← he]
  exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) v (Pi.single i 1) x

theorem tsupport_cellGradient_subset (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    tsupport (OAI.Analysis.PDE.Variational.cellGradient φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hn
  apply hx
  ext i
  simp [OAI.Analysis.PDE.Variational.cellGradient, fderiv_of_notMem_tsupport ℝ hn]

/-- Distributional differentiation of the actual divergence equation.
This uses the commutation of the classical derivatives only on the test
function, not on the weak solution. -/
theorem WeakDivergenceEquation.differentiate
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {H Hd : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f fd : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f)
    (hH : HasWeakDirectionalDerivativeOn volume Ω v H Hd)
    (hf : HasWeakDirectionalDerivativeOn volume Ω v f fd) :
    WeakDivergenceEquation Ω Hd fd := by
  intro φ hφ hs hsub
  have hψ : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x v) :=
    (hφ.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply contDiff_const
  have hψs : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) := hs.fderiv_apply ℝ v
  have hψsub : tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hsub
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply support_fderiv_subset ℝ
    intro hz
    apply hx
    change fderiv ℝ φ x v = 0
    rw [hz, zero_apply]
  have heH := hH (OAI.Analysis.PDE.Variational.cellGradient φ) ((contDiff_cellGradient hφ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (hasCompactSupport_cellGradient hs) ((tsupport_cellGradient_subset φ).trans hsub)
  have hef := hf φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub
  simp only [RCLike.inner_apply, conj_trivial] at hef
  have hef' : (∫ x, fd x * φ x) = -(∫ x, f x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using hef
  simp_rw [fderiv_cellGradient_comm hφ] at heH
  rw [hweak _ hψ hψs hψsub] at heH
  exact heH.trans hef'.symm

/-- In particular, differentiating a variable-coefficient equation yields
the true differentiated flux, including its coefficient commutator. -/
theorem WeakDivergenceEquation.differentiate_coefficient
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A)
    (G Gj : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {f fd : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (G x)) f)
    (hG : HasWeakDirectionalDerivativeOn volume Ω v G Gj)
    (hf : HasWeakDirectionalDerivativeOn volume Ω v f fd) :
    WeakDivergenceEquation Ω
      (fun x ↦ A x (Gj x) + fderiv ℝ A x v (G x)) fd :=
  hweak.differentiate (hG.operator_apply volume A hA G Gj) hf

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Divergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Summing the actual weak coordinate derivatives gives an L²
divergence and its integration-by-parts identity. -/
theorem weak_negative_divergence
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hR : MemLp R 2 volume) (G : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hder : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (G i)) :
    MemLp (fun x ↦ -∑ i, G i x i) 2 volume ∧
      WeakDivergenceEquation Ω R (fun x ↦ -∑ i, G i x i) := by
  refine ⟨(memLp_finsetSum _ (fun i _ ↦ memLp_cell_component (hG i) i)).neg, ?_⟩
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hD (i : Fin (m + 1)) : MemLp (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume :=
    (OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) _).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hi (i : Fin (m + 1)) : Integrable (fun x ↦ R x i * fderiv ℝ φ x (Pi.single i 1)) :=
    (memLp_cell_component hR i).integrable_mul (hD i)
  have hgφ (i : Fin (m + 1)) : Integrable (fun x ↦ G i x i * φ x) :=
    (memLp_cell_component (hG i) i).integrable_mul hφ2
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ (R x) (OAI.Analysis.PDE.Variational.cellGradient φ x) = ∑ i, R x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he : (∑ i, ∫ x, R x i * fderiv ℝ φ x (Pi.single i 1)) =
      -∑ i, ∫ x, G i x i * φ x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh := (hder i).component i φ (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs hsub
    linarith
  rw [he]
  simp_rw [neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ ↦ hgφ i)]

theorem integrable_inner_memLp_test
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hH : MemLp H 2 volume)
    {φ : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (H x) (φ x)) := by
  apply (integrable_inner_compact_test volume (hH.toLp H) hφ hs).congr
  filter_upwards [hH.coeFn_toLp] with x hx
  rw [hx]

/-- Remove an explicitly known divergence flux from the equation. -/
theorem WeakDivergenceEquation.subtract_flux
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    {f r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω (fun x ↦ H x + R x) f)
    (hRder : WeakDivergenceEquation Ω R r)
    (hH : MemLp H 2 volume) (hR : MemLp R 2 volume)
    (hf : MemLp f 2 volume) (hr : MemLp r 2 volume) :
    WeakDivergenceEquation Ω H (fun x ↦ f x - r x) := by
  intro φ hφ hs hsub
  have hiH := integrable_inner_memLp_test hH
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) (hasCompactSupport_cellGradient hs)
  have hiR := integrable_inner_memLp_test hR
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) (hasCompactSupport_cellGradient hs)
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have he := hweak φ hφ hs hsub
  have heR := hRder φ hφ hs hsub
  simp_rw [inner_add_left] at he
  rw [integral_add hiH hiR, heR] at he
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x ↦ f x * φ x) (g := fun x ↦ r x * φ x)
    (hf.integrable_mul hp) (hr.integrable_mul hp)]
  linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_RegularDivergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem lp_coeFn_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (u : ι → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[volume] fun x ↦ ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 volume
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), ih] with x hx hy
    simpa only [Finset.sum_insert hi, Pi.add_apply, hy] using hx

theorem weak_negative_divergence_regular
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (R : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (G : Fin (m + 1) → Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hG : ∀ i, WeakRegularity Ω k (G i))
    (hder : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (G i)) :
    ∃ D : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      WeakRegularity Ω k D ∧ WeakDivergenceEquation Ω R D := by
  let g : Fin (m + 1) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLp (G i)
  let D := -(∑ i, g i)
  have hgreg (i : Fin (m + 1)) : WeakRegularity Ω k (g i) :=
    (hG i).map (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hD : WeakRegularity Ω k D :=
    (OAI.Analysis.PDE.Weak.WeakRegularity.finset_sum Finset.univ g (fun i _ ↦ hgreg i)).neg
  have hproj : ∀ᵐ x ∂volume, ∀ i, g i x = G i x i := by
    apply ae_all_iff.mpr
    intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp (G i)
  have hDcoe : (D : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) =ᵐ[volume] fun x ↦ -∑ i, G i x i := by
    filter_upwards [Lp.coeFn_neg (∑ i, g i), lp_coeFn_finset_sum Finset.univ g, hproj]
      with x hx hy hz
    change D x = -(∑ i, g i) x at hx
    rw [hx, hy]
    simp only [hz]
  obtain ⟨-, he⟩ := weak_negative_divergence (Lp.memLp R) (fun i ↦ G i)
    (fun i ↦ Lp.memLp (G i)) hder
  refine ⟨D, hD, ?_⟩
  intro φ hφ hs hsub
  rw [he φ hφ hs hsub]
  apply integral_congr_ae
  filter_upwards [hDcoe] with x hx
  rw [hx]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_RegularSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The explicitly differentiated scalar source retains all available
weak derivatives of the source and the gradient commutator terms. -/
theorem differentiated_equation_regular
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : SmoothBounded A)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (G : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (Gd : Fin (m + 1) → Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hG : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) G (Gd i))
    (hGreg : WeakRegularity Ω k G) (hGdreg : ∀ i, WeakRegularity Ω k (Gd i))
    (f fd : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hfdreg : WeakRegularity Ω k fd) (j : Fin (m + 1))
    (hf : HasWeakDirectionalDerivativeOn volume Ω (Pi.single j 1) f fd)
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (G x)) f) :
    ∃ F : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      WeakRegularity Ω k F ∧ WeakDivergenceEquation Ω (fun x ↦ A x (Gd j x)) F := by
  let Aj := coordinateDerivative A j
  have hAj : SmoothBounded Aj := hA.partial j
  obtain ⟨M, hM⟩ := hA.bound
  obtain ⟨D, hD⟩ := hAj.bound
  have hAji (i : Fin (m + 1)) : SmoothBounded (coordinateDerivative Aj i) := hAj.partial i
  choose B hB using fun i ↦ (hAji i).bound
  let T := fieldMultiplierCLM (μ := volume) Aj hAj.1.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  let Ti := fun i ↦ fieldMultiplierCLM (μ := volume) (coordinateDerivative Aj i)
    (hAji i).1.continuous.aestronglyMeasurable (Eventually.of_forall (hB i))
  let R := T G
  let Rd := fun i ↦ T (Gd i) + Ti i G
  have hRdreg (i : Fin (m + 1)) : WeakRegularity Ω k (Rd i) :=
    ((hGdreg i).operator_mul Aj hAj hD).add
      (hGreg.operator_mul (coordinateDerivative Aj i) (hAji i) (hB i))
  have hRcoe : (R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) =ᵐ[volume] fun x ↦ Aj x (G x) :=
    fieldMultiplierCLM_ae Aj hAj.1.continuous.aestronglyMeasurable (Eventually.of_forall hD) G
  have hRder (i : Fin (m + 1)) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (Rd i) := by
    have hr := (hG i).operator_apply volume Aj (hAj.1.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) G (Gd i)
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
    · filter_upwards [hRcoe] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [fieldMultiplierCLM_ae Aj hAj.1.continuous.aestronglyMeasurable
        (Eventually.of_forall hD) (Gd i),
        fieldMultiplierCLM_ae (coordinateDerivative Aj i) (hAji i).1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hB i)) G, Lp.coeFn_add (T (Gd i)) (Ti i G)] with x hx hy hz
      intro _
      change Aj x (Gd i x) + fderiv ℝ Aj x (Pi.single i 1) (G x) = Rd i x
      rw [hz]
      change Aj x (Gd i x) + fderiv ℝ Aj x (Pi.single i 1) (G x) = T (Gd i) x + Ti i G x
      rw [hx, hy]
      rfl
  obtain ⟨divR, hdivreg, heR⟩ := weak_negative_divergence_regular R Rd hRdreg hRder
  have heW := hweak.differentiate_coefficient A (hA.1.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) G (Gd j) (hG j) hf
  have heW' : WeakDivergenceEquation Ω (fun x ↦ A x (Gd j x) + R x) fd := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on heW (subset_refl _)
    · filter_upwards [hRcoe] with x hx
      intro _
      rw [hx]
      rfl
    · exact Eventually.of_forall fun _ _ ↦ rfl
  have hAG : MemLp (fun x ↦ A x (Gd j x)) 2 volume :=
    fieldMultiplier_memLp A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hM) (Gd j)
  have he := heW'.subtract_flux heR hAG (Lp.memLp R) (Lp.memLp fd) (Lp.memLp divR)
  refine ⟨fd - divR, hfdreg.sub hdivreg, ?_⟩
  intro φ hφ hs hsub
  rw [he φ hφ hs hsub]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub fd divR] with x hx
  rw [hx]
  rfl

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Halfspace_Regularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Arbitrary finite-order boundary regularity for the genuine weak
zero-Dirichlet equation on a halfspace. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem halfspace_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A)
    (hinv : SmoothBounded (fun x => (realOperatorEntry (A x) k k)⁻¹))
    {lam Λ D : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hf : WeakRegularity ({x | 0 < x k} ∩ U) N f)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 := by
  let H : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := {x | 0 < x k}
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_apply k)
  have hAm := fieldMultiplierCLM_ae (μ := volume) A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hAM)
  induction N generalizing U p f with
  | zero =>
    have hem := he.congr_ae (hAm p.2).symm Filter.EventuallyEq.rfl
    obtain ⟨V, hV, hxV, hVU, hder, _⟩ := local_halfspace_H2_near_point k A hA.1
      hlam hΛ hD hAM hDA hell p hp f hU hem x₀ hx₀
    refine ⟨V, hV, hxV, hVU, ?_⟩
    intro j
    obtain ⟨g, hg⟩ := hder j
    exact ⟨g, hg, trivial⟩
  | succ N ih =>
    obtain ⟨U₁, hU₁, hxU₁, hU₁U, hreg⟩ := ih hU p hp f hf.pred he hx₀
    have he₁ : WeakDivergenceEquation (H ∩ U₁) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right H hU₁U)
        (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
    have hem := he₁.congr_ae (hAm p.2).symm Filter.EventuallyEq.rfl
    obtain ⟨U₂, hU₂, hxU₂, hU₂₁, _, htan⟩ := local_halfspace_H2_near_point k A hA.1
      hlam hΛ hD hAM hDA hell p hp f hU₁ hem x₀ hxU₁
    have h21 : H ∩ U₂ ⊆ H ∩ U₁ := inter_subset_inter_right H hU₂₁
    have h2U : H ∩ U₂ ⊆ H ∩ U := h21.trans (inter_subset_inter_right H hU₁U)
    have hchoices (j : Fin (m + 1)) : ∃ q : H1Pair m, q ∈ H1Zero H ∧
        (j ≠ k → HasWeakDirectionalDerivativeOn volume (H ∩ U₂) (Pi.single j 1) p.2 q.2) := by
      by_cases hj : j = k
      · exact ⟨p, hp, fun hn => False.elim (hn hj)⟩
      · obtain ⟨q, hq, _, hd⟩ := htan j hj
        exact ⟨q, hq, fun _ => hd⟩
    choose Q hQ hQg using hchoices
    have hbase : WeakRegularity (H ∩ U₁) (N + 1) p.2 := hreg
    choose Gd hGd hGreg using hreg
    have hGd₂ (j) := (hGd j).mono volume h21
    have hGreg₂ (j) := (hGreg j).mono_domain h21
    have he₂ : WeakDivergenceEquation (H ∩ U₂) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he h2U (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun _ _ => rfl)
    have hnext (j : Fin (m + 1)) : ∃ W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m),
        IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U₂ ∧
          (j ≠ k → WeakRegularity (H ∩ W) (N + 1) (Q j).2) := by
      by_cases hj : j = k
      · exact ⟨U₂, hU₂, hxU₂, subset_rfl, fun hn => False.elim (hn hj)⟩
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2 Gd hGd₂
        (hbase.pred.mono_domain h21) hGreg₂ f fd (hfdreg.mono_domain h2U) j
        (hfd.mono volume h2U) he₂
      have heq := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.vector_unique (hH.inter hU₂)
        (Lp.memLp (Gd j)) (Lp.memLp (Q j).2) (hGd₂ j) (hQg j hj)
      have heQ : WeakDivergenceEquation (H ∩ U₂) (fun x => A x ((Q j).2 x)) F := by
        apply OAI.Analysis.PDE.Variational.weakEquation_congr_on heF (subset_refl _)
        · filter_upwards [heq] with x hx
          exact fun hxs => congrArg (A x) (hx hxs).symm
        · exact Eventually.of_forall fun _ _ => rfl
      obtain ⟨W, hW, hxW, hWU₂, hWr⟩ := ih hU₂ (Q j) (hQ j) F hF heQ hxU₂
      exact ⟨W, hW, hxW, hWU₂, fun _ => hWr⟩
    choose W hW hxW hWU₂ hWr using hnext
    let V := U₂ ∩ ⋂ j, W j
    have hVU₂ : V ⊆ U₂ := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun x hx => mem_iInter.mp hx.2 j
    have hV : IsOpen V := hU₂.inter (isOpen_iInter_of_finite hW)
    have hxV : x₀ ∈ V := ⟨hxU₂, mem_iInter.mpr hxW⟩
    have hV₂ : H ∩ V ⊆ H ∩ U₂ := inter_subset_inter_right H hVU₂
    have hVU : V ⊆ U := hVU₂.trans (hU₂₁.trans hU₁U)
    have hder (j) (hj : j ≠ k) := (hQg j hj).mono volume hV₂
    have hregular (j) (hj : j ≠ k) :=
      (hWr j hj).mono_domain (inter_subset_inter_right H (hVW j))
    have heV : WeakDivergenceEquation (H ∩ V) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right H hVU)
        (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
    obtain ⟨gn, hgn, hgnreg⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_gradient_regular (hH.inter hV) hp k (N + 1)
      (fun i j x => realOperatorEntry (A x) i j)
      (fun i j => smoothBounded_realOperatorEntry hA i j) hinv hlam
      (fun i j x => (realOperatorEntry_norm_le (A x) i j).trans (hAM x))
      (fun i j l x => (realOperatorEntry_derivative_norm_le A (hA.1.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i j l x).trans (hDA x))
      (fun x => realOperatorEntry_diagonal_lower (A x) (hell x) k)
      (fun x => A x (p.2 x))
      (fieldMultiplier_memLp A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2)
      (fun x i => realOperatorEntry_apply (A x) (p.2 x) i) f (Lp.memLp f) heV
      (fun j => (Q j).2) (fun j => Lp.memLp (Q j).2) hder
      ((hbase.mono_domain (hV₂.trans h21)).function)
      ((hf.mono_domain (inter_subset_inter_right H hVU)).function)
      (fun j hj => (hregular j hj).function)
    refine ⟨V, hV, hxV, hVU, ?_⟩
    intro j
    by_cases hj : j = k
    · subst j
      exact ⟨gn, hgn, hgnreg⟩
    · exact ⟨(Q j).2, hder j hj, hregular j hj⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_ValueRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem H1Zero.value_regular_of_gradient_regular
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m} (hp : p ∈ H1Zero Ω₀)
    {N : ℕ} (hgrad : WeakRegularity Ω N p.2) : WeakRegularity Ω (N + 1) p.1 := by
  intro j
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e
  refine ⟨pr.compLp p.2, ?_, hgrad.map pr⟩
  intro φ hφ hs hsub
  have he := OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j φ hφ hs
  have hleft : (∫ x, (pr.compLp p.2) x * φ x) = ∫ x, p.2 x j * φ x := by
    apply integral_congr_ae
    filter_upwards [pr.coeFn_compLp p.2] with x hx
    rw [hx]
    rfl
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hleft.trans he

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Halfspace_Smooth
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

/-- Smooth coefficients which are fixed off a compact patch require no
supplied derivative bounds or inverse-regularity assumptions. -/
theorem halfspace_smooth_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K)
    (A₀ : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hfixed : ∀ x ∉ K, A x = A₀)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hf : WeakRegularity ({x | 0 < x k} ∩ U) N f)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 2) p.1 := by
  have hAb := smoothBounded_of_eq_const_off_compact hA hK A₀ hfixed
  obtain ⟨Λ, hΛ⟩ := hAb.bound
  obtain ⟨D, hD0, hD⟩ := exists_fderiv_bound_of_eq_const_off_compact hA hK A₀ hfixed
  have hi : SmoothBounded (fun x => (realOperatorEntry (A x) k k)⁻¹) :=
    smoothBounded_inv_of_eq_const_off_compact (contDiff_realOperatorEntry A hA k k)
      (fun x => ne_of_gt (hlam.trans_le (realOperatorEntry_diagonal_lower (A x) (hell x) k)))
      hK (realOperatorEntry A₀ k k) (fun x hx => by rw [hfixed x hx])
  obtain ⟨V, hV, hxV, hVU, hr⟩ := halfspace_regular_near_point k A hAb hi hlam
    ((norm_nonneg _).trans (hΛ 0)) hD0 hΛ hD hell N hU p hp f hf he hx₀
  exact ⟨V, hV, hxV, hVU, hr, OAI.Analysis.PDE.Weak.H1Zero.value_regular_of_gradient_regular hp hr⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SmoothExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

theorem ellipticExtension_smoothBounded {m : ℕ}
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    {θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (lam : ℝ) : SmoothBounded (ellipticExtension A θ lam) := by
  let : NormedAddCommGroup (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    ContinuousLinearMap.toNormedSpace
  let C := lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m := fun x ↦ θ x • (A x - C)
  have hB : ContDiff ℝ ∞ B := hθ.smul (hA.sub contDiff_const)
  have hBs : HasCompactSupport B := hs.smul_right
  have heq : ellipticExtension A θ lam = (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ C) + B := by
    funext x
    change θ x • A x + (1 - θ x) • (lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)) =
      C + θ x • (A x - C)
    change θ x • A x + (1 - θ x) • C = C + θ x • (A x - C)
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [heq]
  exact (smoothBounded_const (m := m) C).add (smoothBounded_of_hasCompactSupport hB hBs)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SmoothRegularity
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

theorem smooth_scalar_weak_derivative
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin (m + 1)) :
    HasWeakDirectionalDerivative volume (Pi.single j 1) f (coordinateDerivative f j) := by
  intro φ hφ hs
  simpa only [coordinateDerivative, RCLike.inner_apply, conj_trivial, mul_comm] using
    OAI.Analysis.PDE.Green.integral_directional_by_parts hφ hf hs (Pi.single j 1)

theorem weakRegularity_of_smooth_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    WeakRegularity Ω k ((hf.continuous.memLp_of_hasCompactSupport hs).toLp f) := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih =>
    intro j
    have hd := contDiff_coordinateDerivative hf j
    have hds : HasCompactSupport (coordinateDerivative f j) := hs.fderiv_apply ℝ _
    let g : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
      (hd.continuous.memLp_of_hasCompactSupport hds).toLp (coordinateDerivative f j)
    refine ⟨g, ?_, ih hd hds⟩
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume
      (smooth_scalar_weak_derivative (hf.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) j).on
    · filter_upwards [(hf.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [(hd.continuous.memLp_of_hasCompactSupport hds).coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Halfspace_LocalSmooth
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

/-- Actual finite-order boundary regularity with only local ellipticity
and smooth local data. No coefficient derivative estimates are inputs. -/
theorem halfspace_local_smooth_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 2) p.1 := by
  obtain ⟨θ, U₀, hU₀, hxU₀, hU₀U, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hU hx₀
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ ∞ B := (ellipticExtension_smoothBounded hA hθ hθs lam).1
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hfixed : ∀ y ∉ tsupport θ, B y = lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m) := by
    intro y hy
    simp [B, ellipticExtension, image_eq_zero_of_notMem_tsupport hy]
  let gθ := fun y => θ y * g y
  have hgθ : ContDiff ℝ ∞ gθ := hθ.mul hg
  have hsθ : HasCompactSupport gθ := hθs.mul_right
  let fθ : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hgθ.continuous.memLp_of_hasCompactSupport hsθ).toLp gθ
  have hfθ : WeakRegularity ({x | 0 < x k} ∩ U₀) N fθ :=
    weakRegularity_of_smooth_compact hgθ hsθ _ N
  have heB : WeakDivergenceEquation ({x | 0 < x k} ∩ U₀) (fun y => B y (p.2 y)) fθ := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right _ hU₀U)
    · apply Eventually.of_forall
      intro y hy
      rw [show B y = A y from ellipticExtension_eq lam (hθone y hy.2)]
    · filter_upwards [hfg, (hgθ.continuous.memLp_of_hasCompactSupport hsθ).coeFn_toLp] with y hy hz
      intro hyU
      rw [hz, hy ⟨hyU.1, hU₀U hyU.2⟩]
      change θ y * g y = g y
      rw [hθone y hyU.2, one_mul]
  obtain ⟨V, hV, hxV, hVU₀, hr, hv⟩ := halfspace_smooth_regular_near_point k B hB hθs
    (lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)) hfixed hlam hBe N hU₀ p hp fθ hfθ heB hxU₀
  exact ⟨V, hV, hxV, hVU₀.trans hU₀U, hr, hv⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_LocalProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [SecondCountableTopology X] in
/-- Local weak derivatives become global after multiplication by an operator
field supported within the local domain. -/
theorem HasWeakDirectionalDerivativeOn.operator_apply_larger_domain
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω V : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hAs : tsupport A ⊆ V)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ (Ω ∩ V) v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hφΩ
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsubV : tsupport B ⊆ V := by
    apply Subset.trans ?_ hAs
    apply closure_minimal _ (isClosed_tsupport A)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero, zero_apply]
  have hBsubΩ : tsupport B ⊆ Ω := by
    apply Subset.trans ?_ hφΩ
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero]
  have hBsub : tsupport B ⊆ Ω ∩ V := fun x hx => ⟨hBsubΩ hx, hBsubV hx⟩
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D := hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_SupportedRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem SupportedRegularityOn.support {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularityOn Ω K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1

omit [CompleteSpace E] in
theorem SupportedRegularityOn.add {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K k u) (hv : SupportedRegularityOn Ω K k v) :
    SupportedRegularityOn Ω K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩

/-- A smooth compactly supported coefficient localizes a finite weak
derivative hierarchy, including the support of every resulting derivative. -/
theorem WeakRegularity.compact_operator_mul_on
    {Ω V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity (Ω ∩ V) k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hs : HasCompactSupport A) (hK : tsupport A ⊆ K) (hΩ : tsupport A ⊆ V)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    SupportedRegularityOn Ω K k
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero =>
    filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) u] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hM) u] with x hx
      intro hn
      rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi := contDiff_coordinateDerivative hA i
    have hAs : HasCompactSupport (coordinateDerivative A i) := hs.fderiv_apply ℝ _
    have hAsub : tsupport (coordinateDerivative A i) ⊆ tsupport A :=
      tsupport_fderiv_apply_subset ℝ _
    obtain ⟨D, hD⟩ := (smoothBounded_of_hasCompactSupport hAi hAs).bound
    let ag := fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := (hd.operator_apply_larger_domain volume A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hΩ u g)
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hs hK hΩ hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hAs
          (hAsub.trans hK) (hAsub.trans hΩ) hD)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_DerivativeFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem supportedDerivativeChoiceOn_spec {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K (k + 1) u) (i : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u (supportedDerivativeChoiceOn Ω K k u i) ∧
      SupportedRegularityOn Ω K k (supportedDerivativeChoiceOn Ω K k u i) := by
  unfold supportedDerivativeChoiceOn
  rw [dite_eq_left hu]
  exact Classical.choose_spec (hu.2 i)

omit [CompleteSpace E] in
theorem weakDerivativeWordOn_regular {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K k u) (α : List (Fin (m + 1))) (hα : α.length ≤ k) :
    SupportedRegularityOn Ω K (k - α.length) (weakDerivativeWordOn Ω K k u α) := by
  induction α with
  | nil => simpa only [weakDerivativeWordOn, List.length_nil, Nat.sub_zero] using hu
  | cons i α ih =>
    have hlt : α.length < k := hα
    have ht : α.length ≤ k := hlt.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    have hr := ih ht
    rw [heq] at hr
    exact (supportedDerivativeChoiceOn_spec hr i).2

omit [CompleteSpace E] in
theorem supportedRegularityOn_derivative_family {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularityOn Ω K k u) :
    ∃ U : List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)), U [] = u ∧
      (∀ α, α.length ≤ k → ∀ᵐ x ∂volume, x ∉ K → U α x = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (U α) (U (i :: α))) := by
  refine ⟨weakDerivativeWordOn Ω K k u, rfl, ?_, ?_⟩
  · intro α hα
    exact (weakDerivativeWordOn_regular hu α hα).support
  · intro α hα i
    have hr := weakDerivativeWordOn_regular hu α hα.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    rw [heq] at hr
    have hd := (supportedDerivativeChoiceOn_spec hr i).1
    exact hd

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_InteriorRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Every finite level of interior weak regularity follows from the actual
divergence equation, by iterating the difference-quotient energy estimate. -/
theorem interior_regular_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (hf : WeakRegularity Ω k f)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  induction k generalizing Ω p f with
  | zero =>
    obtain ⟨V, hV, hxV, hsub, hd⟩ := interior_H1_derivatives_near_point
      A (hA.1.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hlam hΩ hell p hp f he hx
    refine ⟨V, hV, hxV, hsub, ?_⟩
    intro i
    obtain ⟨q, hq, hdv, hdg⟩ := hd i
    exact ⟨q, hq, hdv, hdg, trivial⟩
  | succ k ih =>
    obtain ⟨U, hU, hxU, hUΩ, hreg⟩ := ih hΩ hell p hp f hf.pred he hx
    have hgradreg := OAI.Analysis.PDE.Weak.H1Regularity.gradient hreg
    choose Q hQ hQv hQg hQr using hreg
    have heU : WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ (Eventually.of_forall fun _ _ ↦ rfl)
        (Eventually.of_forall fun _ _ ↦ rfl)
    have hnext (j : Fin (m + 1)) :
        ∃ W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
          H1Regularity W (k + 1) (Q j) := by
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2
        (fun i ↦ (Q i).2) hQg hgradreg.pred (fun i ↦ (hQr i).gradient)
        f fd (hfdreg.mono_domain hUΩ) j (hfd.mono volume hUΩ) heU
      exact ih hU (fun y hy z ↦ hell y (hUΩ hy) z) (Q j) (hQ j) F hF heF hxU
    choose W hW hxW hWU hWr using hnext
    let V := U ∩ ⋂ j, W j
    have hVU : V ⊆ U := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun y hy ↦ mem_iInter.mp hy.2 j
    refine ⟨V, hU.inter (isOpen_iInter_of_finite hW), ⟨hxU, mem_iInter.mpr hxW⟩,
      hVU.trans hUΩ, ?_⟩
    intro j
    exact ⟨Q j, hQ j, (hQv j).mono volume hVU, (hQg j).mono volume hVU,
      (hWr j).mono_domain (hVW j)⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SmoothInterior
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

/-- Smooth local coefficients and smooth local data give every finite order
of actual weak interior regularity. No global coefficient bounds are assumed. -/
theorem smooth_interior_regular_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  let B := ellipticExtension A θ lam
  have hB : SmoothBounded B := ellipticExtension_smoothBounded hA hθ hθs lam
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  let gθ := fun y ↦ θ y * g y
  have hgθ : ContDiff ℝ ∞ gθ := hθ.mul hg
  have hsθ : HasCompactSupport gθ := hθs.mul_right
  let fθ : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hgθ.continuous.memLp_of_hasCompactSupport hsθ).toLp gθ
  have hfθ : WeakRegularity U k fθ := weakRegularity_of_smooth_compact hgθ hsθ U k
  have heB : WeakDivergenceEquation U (fun y ↦ B y (p.2 y)) fθ := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ
    · apply Eventually.of_forall
      intro y hy
      rw [show B y = A y from ellipticExtension_eq lam (hθone y hy)]
    · filter_upwards [hfg, (hgθ.continuous.memLp_of_hasCompactSupport hsθ).coeFn_toLp] with y hy hz
      intro hyU
      rw [hz, hy (hUΩ hyU)]
      change θ y * g y = g y
      rw [hθone y hyU, one_mul]
  obtain ⟨V, hV, hxV, hVU, hreg⟩ := interior_regular_near_point B hB hlam k hU
    (fun y _ z ↦ hBe y z) p hp fθ hfθ heB hxU
  exact ⟨V, hV, hxV, hVU.trans hUΩ, hreg⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_LocalFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Localization retains all derivatives on the ambient domain, including
when the compact cutoff crosses its boundary. -/
theorem weakRegularity_local_family_on
    {Ω V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ V)
    {k : ℕ} {u : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity (Ω ∩ V) k u) :
    ∃ (W K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ᵐ y ∂volume, y ∈ W → U [] y = u y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨η, W, hW, hxW, hWV, hη, hηs, hηsub, _, hηone⟩ :=
    exists_cutoff_with_open_plateau hV hx
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ →L[ℝ] ℝ := fun y => η y • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := hη.smul contDiff_const
  have hAs : HasCompactSupport A := hηs.smul_right
  have hAsub : tsupport A ⊆ tsupport η := tsupport_smul_subset_left η _
  obtain ⟨M, hM⟩ := (smoothBounded_of_hasCompactSupport hA hAs).bound
  let v := fieldMultiplierCLM (μ := volume) A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u
  have hv : SupportedRegularityOn Ω (tsupport η) k v :=
    hu.compact_operator_mul_on A hA hAs hAsub (hAsub.trans hηsub) hM
  obtain ⟨U, hU, hUs, hUd⟩ := supportedRegularityOn_derivative_family hv
  refine ⟨W, tsupport η, U, hW, hxW, hWV, hηs, hηsub, ?_, hUs, hUd⟩
  rw [hU]
  filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u] with y hy
  intro hyW
  rw [hy]
  change η y * u y = u y
  rw [hηone y hyW, one_mul]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Halfspace_Family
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

/-- A genuine weak halfspace solution with smooth data supplies a complete
compactly supported derivative family, ready for finite reflection. -/
theorem halfspace_smooth_derivative_family
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (F : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ y ∂volume, y ∈ V → F [] y = p.1 y) ∧
      (∀ α, α.length ≤ N + 2 → ∀ᵐ y ∂volume, y ∉ K → F α y = 0) ∧
      (∀ α, α.length < N + 2 → ∀ i,
        HasWeakDirectionalDerivativeOn volume {x | 0 < x k} (Pi.single i 1) (F α) (F (i :: α))) := by
  obtain ⟨W, hW, hxW, hWU, _, hr⟩ := halfspace_local_smooth_regular_near_point
    k A hA hlam N hU hell p hp f g hg hfg he hx₀
  obtain ⟨V, K, F, hV, hxV, hVW, hK, hKW, hF, hs, hd⟩ :=
    weakRegularity_local_family_on hW hxW hr
  exact ⟨V, K, F, hV, hxV, hVW.trans hWU, hK, hKW.trans hWU, hF, hs, hd⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak OAI.Analysis.PDE.Variational

/-- A true weak Dirichlet solution with smooth coefficients and load has
representatives of every finite differentiability order across the flat
boundary, locally agreeing with the solution on the open halfspace. -/
theorem halfspace_weak_solution_contDiff_representative
    {m : ℕ} (k : Fin (m + 1))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀x ∈ U, ∀z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : OAI.Analysis.PDE.Weak.H1Pair m) (hp : p ∈ OAI.Analysis.PDE.Weak.H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐx, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : OAI.Analysis.PDE.Weak.WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃(V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      ∀ᵐx, x ∈ {x | 0 < x k} ∩ V → p.1 x = w x := by
  obtain ⟨V,K,F,hV,hxV,hVU,hK,_hKU,hFeq,hFs,hFd⟩ :=
    OAI.Analysis.PDE.Weak.halfspace_smooth_derivative_family k A hA hlam (m + q) hU hell p hp f g hg hfg he hx₀
  obtain ⟨w,hw,hweq⟩ := exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    k (show m + 1 + q < m + q + 2 by omega) F hK hFs hFd
  refine ⟨V,w,hV,hxV,hVU,hw,?_⟩
  filter_upwards [hFeq,hweq] with x hxF hxw
  intro hx
  exact (hxF hx.2).symm.trans (hxw hx.1)

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Flux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem contDiff_indexedFlux
    {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (indexedFlux A u) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  change ContDiff ℝ 1 (L ∘ fun x i ↦
    ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1))
  apply L.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

theorem indexedDivergence_flux
    {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ}
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ I) :
    indexedDivergence (indexedFlux A u) x =
      indexedNondivergenceOperator A u x +
        ∑ j, (∑ i, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have ha (i j : I) : DifferentiableAt ℝ (fun y ↦ A y i j) x :=
    (contDiff_pi.mp (contDiff_pi.mp hA i) j).differentiable one_ne_zero x
  have hg (j : I) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    (hd.clm_apply contDiff_const).differentiable one_ne_zero x
  have he (i : I) :
      fderiv ℝ (fun y ↦ indexedFlux A u y i) x (EuclideanSpace.single i 1) =
        ∑ j, (A x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    change fderiv ℝ (fun y ↦ ∑ j, A y i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) x _ = _
    have hs : fderiv ℝ (fun y ↦ ∑ j, A y i j *
        fderiv ℝ u y (EuclideanSpace.single j 1)) x =
        ∑ j, fderiv ℝ (fun y ↦ A y i j *
          fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
      fderiv_fun_sum (u := Finset.univ)
        (A := fun j y ↦ A y i j * fderiv ℝ u y (EuclideanSpace.single j 1))
        (fun j _ ↦ (ha i j).mul (hg j))
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (ha i j) (hg j)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x _ _ (hd.differentiable one_ne_zero x)]
    ring
  unfold indexedDivergence
  simp_rw [he, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- The cofactor conservation law removes the first-order term in the
divergence of the Moore flux. This identifies the variational operator with
the derivative of the determinant, with its actual sign and normalization. -/
theorem moore_flux_divergence {n : ℕ} {ψ u : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u) (x : CoordinateSpace n 4) :
    indexedDivergence
      (indexedFlux (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) u) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x := by
  have hA : ContDiff ℝ 1
      (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  rw [indexedDivergence_flux hA hu]
  have hz (j : Fin n × Fin 4) :
      (∑ i, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) i j)
        x (EuclideanSpace.single i 1)) = 0 := mooreRealMatrix_divergence hψ x j
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
  exact mooreRealMatrix_linearization_at _ hu.contDiffAt

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_Gradient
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

theorem H1Zero.gradient_component_eq_of_value_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero univ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 1 u)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) (j : Fin (m + 1)) :
    ∀ᵐ x ∂volume, x ∈ Ω → p.2 x j = fderiv ℝ u x (Pi.single j 1) := by
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdu : Continuous du := OAI.Analysis.PDE.Green.continuous_directional hu _
  have hpj : MemLp (fun x ↦ p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hlocal : LocallyIntegrableOn (fun x ↦ p.2 x j - du x) Ω volume :=
    ((hpj.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω).sub
      (hdu.locallyIntegrable.locallyIntegrableOn Ω)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal ?_
  · filter_upwards [hz] with x hx
    exact fun hxs ↦ sub_eq_zero.mp (hx hxs)
  intro φ hφ hs hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hi : Integrable (fun x ↦ φ x * p.2 x j) :=
    hφ2.integrable_mul hpj
  have hd : Integrable (fun x ↦ φ x * du x) :=
    (hφ.continuous.mul hdu).integrable_of_hasCompactSupport hs.mul_right
  have he := OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j φ hφ1 hs
  have he' := OAI.Analysis.PDE.Green.integral_directional_by_parts (μ := volume) hφ1 hu hs (Pi.single j 1)
  have hv : (∫ x, p.1 x * fderiv ℝ φ x (Pi.single j 1)) =
      ∫ x, u x * fderiv ℝ φ x (Pi.single j 1) := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hdφ : fderiv ℝ φ x = 0 := by
        by_contra hn
        exact hxs ((support_fderiv_subset ℝ) hn)
      simp [hdφ]
  rw [hv] at he
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub hi hd]
  have he'' : (∫ x, φ x * p.2 x j) = -(∫ x, u x * fderiv ℝ φ x (Pi.single j 1)) := by
    simpa only [mul_comm] using he
  have hu' : (∫ x, φ x * du x) = -(∫ x, u x * fderiv ℝ φ x (Pi.single j 1)) := by
    simpa only [du, mul_comm] using he'
  rw [he'', hu', sub_self]

/-- Once the value component has a C¹ representative, the gradient component
of the actual H¹ completion is its classical gradient on that open set. -/
theorem H1Zero.gradient_eq_of_value_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero univ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 1 u)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    ∀ᵐ x ∂volume, x ∈ Ω → p.2 x = OAI.Analysis.PDE.Variational.cellGradient u x := by
  have hcomp := fun j ↦ OAI.Analysis.PDE.Weak.H1Zero.gradient_component_eq_of_value_eq hΩ hp u hu heq j
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  intro hxs
  ext j
  exact hx j hxs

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

theorem continuous_classicalDivergence {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : ContDiff ℝ 1 H) : Continuous (classicalDivergence H) := by
  apply continuous_finsetSum
  intro i _
  exact OAI.Analysis.PDE.Green.continuous_directional
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH) _

theorem classicalDivergence_weak_equation {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : ContDiff ℝ 1 H) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    WeakDivergenceEquation Ω H (fun x ↦ -classicalDivergence H x) := by
  intro φ hφ hs hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hHi (i : Fin (m + 1)) : ContDiff ℝ 1 (fun y ↦ H y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH
  have hi (i : Fin (m + 1)) :
      Integrable (fun x ↦ H x i * fderiv ℝ φ x (Pi.single i 1)) :=
    ((hHi i).continuous.mul (OAI.Analysis.PDE.Green.continuous_directional hφ1 _)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ _).mul_left
  have hdi (i : Fin (m + 1)) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x) :=
    ((OAI.Analysis.PDE.Green.continuous_directional (hHi i) _).mul hφ.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) =
      ∑ i, H x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he : (∑ i, ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) =
      -∑ i, ∫ x, fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh := OAI.Analysis.PDE.Green.integral_directional_by_parts (μ := volume) hφ1 (hHi i) hs (Pi.single i 1)
    have hh' : (∫ x, fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x) =
        -(∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) := by
      simpa only [mul_comm] using hh
    linarith
  rw [he]
  simp_rw [classicalDivergence, neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ ↦ hdi i)]

/-- A C¹ flux and continuous forcing satisfying the weak equation satisfy
the classical divergence equation at every interior point. -/
theorem WeakDivergenceEquation.classical_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hH : ContDiff ℝ 1 H)
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : Continuous f)
    (he : WeakDivergenceEquation Ω H f) :
    ∀ x ∈ Ω, -classicalDivergence H x = f x := by
  have hd := continuous_classicalDivergence hH
  have hlocal : LocallyIntegrableOn (fun x ↦ -classicalDivergence H x - f x) Ω volume :=
    (hd.neg.sub hf).locallyIntegrable.locallyIntegrableOn Ω
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → -classicalDivergence H x - f x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hs hsub
    have hi : Integrable (fun x ↦ φ x * -classicalDivergence H x) :=
      (hφ.continuous.mul hd.neg).integrable_of_hasCompactSupport hs.mul_right
    have hj : Integrable (fun x ↦ φ x * f x) :=
      (hφ.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_right
    have heq := classicalDivergence_weak_equation hH Ω φ hφ hs hsub
    rw [he φ hφ hs hsub] at heq
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hi hj]
    have heq' : (∫ x, φ x * -classicalDivergence H x) = ∫ x, φ x * f x := by
      simpa only [mul_comm] using heq.symm
    exact sub_eq_zero.mpr heq'
  have hae : (fun x ↦ -classicalDivergence H x) =ᵐ[volume.restrict Ω] f := by
    change ∀ᵐ x ∂volume.restrict Ω, -classicalDivergence H x = f x
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hz] with x hx
    exact fun hy ↦ sub_eq_zero.mp (hx hy)
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hΩ hd.neg.continuousOn hf.continuousOn

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CellTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion

variable {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem cellGradient_comp_reindex (e : Fin (m + 1) ≃ I)
    {u : EuclideanSpace ℝ I → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellEuclideanReindex e x)) (i : Fin (m + 1)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x i =
      fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single (e i) 1) := by
  change fderiv ℝ (u ∘ cellEuclideanReindex e) x (Pi.single i 1) = _
  rw [fderiv_comp x hu (cellEuclideanReindex e).differentiableAt,
    (cellEuclideanReindex e).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    cellEuclideanReindex_single]

theorem classicalDivergence_reindex (e : Fin (m + 1) ≃ I)
    {H : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hH : DifferentiableAt ℝ H (cellEuclideanReindex e x)) :
    OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ coordinateReindex e.symm (H (cellEuclideanReindex e y))) x =
      indexedDivergence H (cellEuclideanReindex e x) := by
  have hi (i : Fin (m + 1)) :
      fderiv ℝ (fun y ↦ coordinateReindex e.symm (H (cellEuclideanReindex e y)) i)
        x (Pi.single i 1) =
      fderiv ℝ (fun y ↦ H y (e i)) (cellEuclideanReindex e x)
        (EuclideanSpace.single (e i) 1) := by
    change fderiv ℝ ((fun y ↦ H y (e i)) ∘ cellEuclideanReindex e) x (Pi.single i 1) = _
    have hh : DifferentiableAt ℝ (fun y ↦ H y (e i)) (cellEuclideanReindex e x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (e i)).differentiableAt.comp _ hH
    rw [fderiv_comp x hh (cellEuclideanReindex e).differentiableAt,
      (cellEuclideanReindex e).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      cellEuclideanReindex_single]
  unfold OAI.Analysis.PDE.Weak.classicalDivergence indexedDivergence
  simp_rw [hi]
  exact e.sum_comp (fun i ↦ fderiv ℝ (fun y ↦ H y i) (cellEuclideanReindex e x)
    (EuclideanSpace.single i 1))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoefficientExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

theorem identityExtendCoefficient_measurable (Ω : Set X) (hΩ : MeasurableSet Ω)
    (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A (μ.restrict Ω)) :
    AEStronglyMeasurable (identityExtendCoefficient Ω A) μ := by
  classical
  exact hA.piecewise hΩ aestronglyMeasurable_const

theorem identityExtendCoefficient_bound (Ω : Set X) (A : X → E →L[ℝ] E)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, x ∈ Ω → ‖A x‖ ≤ M) :
    ∀ᵐ x ∂μ, ‖identityExtendCoefficient Ω A x‖ ≤ max M 1 := by
  filter_upwards [hAM] with x hx
  by_cases hmem : x ∈ Ω
  · rw [identityExtendCoefficient_of_mem Ω A hmem]
    exact (hx hmem).trans (le_max_left _ _)
  · rw [identityExtendCoefficient_of_not_mem Ω A hmem]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)

theorem identityExtendCoefficient_elliptic (Ω : Set X) (A : X → E →L[ℝ] E)
    {lam : ℝ} (hell : ∀ᵐ x ∂μ, x ∈ Ω → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    ∀ᵐ x ∂μ, ∀ v : E,
      min lam 1 * ‖v‖ ^ 2 ≤ inner ℝ v (identityExtendCoefficient Ω A x v) := by
  filter_upwards [hell] with x hx
  intro v
  by_cases hmem : x ∈ Ω
  · rw [identityExtendCoefficient_of_mem Ω A hmem]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hx hmem v)
  · rw [identityExtendCoefficient_of_not_mem Ω A hmem]
    simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right lam 1) (sq_nonneg ‖v‖)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Linear_Divergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem indexedDivergence_eq_trace
    {H : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : EuclideanSpace ℝ I}
    (hH : DifferentiableAt ℝ H x) :
    indexedDivergence H x =
      LinearMap.trace ℝ (EuclideanSpace ℝ I) (fderiv ℝ H x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hd : fderiv ℝ (fun y ↦ H y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ H x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1) = _
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  rfl

/-- Divergence is unchanged by a constant invertible change of coordinates
when the vector flux is transformed contravariantly. The coordinate map
need not be an isometry; this is needed for arbitrary real lattices. -/
theorem indexedDivergence_linear_pullback
    (L : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ J)
    {H : EuclideanSpace ℝ J → EuclideanSpace ℝ J} {x : EuclideanSpace ℝ I}
    (hH : DifferentiableAt ℝ H (L x)) :
    indexedDivergence (fun y ↦ L.symm (H (L y))) x = indexedDivergence H (L x) := by
  have hd : HasFDerivAt (fun y ↦ L.symm (H (L y)))
      (L.symm.toContinuousLinearMap.comp ((fderiv ℝ H (L x)).comp L.toContinuousLinearMap)) x :=
    L.symm.hasFDerivAt.comp x (hH.hasFDerivAt.comp x L.hasFDerivAt)
  rw [indexedDivergence_eq_trace hd.differentiableAt,
    indexedDivergence_eq_trace hH, hd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ I)
    (L.symm.toLinearEquiv.conj (fderiv ℝ H (L x)).toLinearMap) = _
  exact LinearMap.trace_conj' _ _

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Linear_FluxTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section LinearCoordinates
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem gradient_comp_linearEquiv (L : E ≃L[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (L x)) :
    gradient (u ∘ L) x = L.toContinuousLinearMap.adjoint (gradient u (L x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  rw [fderiv_comp x hu L.differentiableAt, L.fderiv]
  rfl

theorem inverse_adjoint_cancel (L : E ≃L[ℝ] F) (v : F) :
    L.symm.toContinuousLinearMap.adjoint (L.toContinuousLinearMap.adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

theorem linearPullbackCoefficient_flux (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (L x)) :
    linearPullbackCoefficient L A x (gradient (u ∘ L) x) = L.symm (A (L x) (gradient u (L x))) := by
  simp only [linearPullbackCoefficient, ContinuousLinearMap.comp_apply,
    gradient_comp_linearEquiv L hu, inverse_adjoint_cancel, ContinuousLinearEquiv.coe_coe]

theorem linearPullbackCoefficient_quadratic (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x v : E) :
    inner ℝ (linearPullbackCoefficient L A x v) v =
      inner ℝ (A (L x) (L.symm.toContinuousLinearMap.adjoint v))
        (L.symm.toContinuousLinearMap.adjoint v) := by
  change inner ℝ (L.symm.toContinuousLinearMap
    (A (L x) (L.symm.toContinuousLinearMap.adjoint v))) v = _
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

end LinearCoordinates

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem indexedFlux_eq_matrix_gradient (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) :
    indexedFlux A u x = Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (A x) (gradient u x) := by
  apply PiLp.ext
  intro i
  change (∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) =
    ∑ j, A x i j * (gradient u x) j
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using
    (inner_gradient_left (f := u) (x := x) (y := EuclideanSpace.single j 1)).symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Linear_CoefficientBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem contDiff_linearPullbackCoefficient (L : E ≃L[ℝ] F)
    {A : F → F →L[ℝ] F} {k : ℕ∞ω} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (linearPullbackCoefficient L A) := by
  unfold linearPullbackCoefficient
  exact contDiff_const.clm_comp ((hA.comp L.contDiff).clm_comp contDiff_const)

/-- Ellipticity is preserved under the same nonorthogonal coordinate
change used for the actual PDE. The denominator is positive even for a
trivial space, so no hidden nontriviality premise is needed. -/
theorem linearPullbackCoefficient_elliptic (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {x : E} {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A (L x) z) z) (v : E) :
    (lam / (‖L.toContinuousLinearMap‖ + 1) ^ 2) * ‖v‖ ^ 2 ≤
      inner ℝ (linearPullbackCoefficient L A x v) v := by
  let w := L.symm.toContinuousLinearMap.adjoint v
  let B := ‖L.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by dsimp [B] <;> positivity
  have hrec : L.toContinuousLinearMap.adjoint w = v := by
    simpa only [w, ContinuousLinearEquiv.symm_symm] using inverse_adjoint_cancel L.symm v
  have hv : ‖v‖ ≤ ‖L.toContinuousLinearMap‖ * ‖w‖ := by
    calc
      ‖v‖ = ‖L.toContinuousLinearMap.adjoint w‖ := congrArg norm hrec.symm
      _ ≤ ‖L.toContinuousLinearMap.adjoint‖ * ‖w‖ :=
        L.toContinuousLinearMap.adjoint.le_opNorm w
      _ = _ := by rw [LinearIsometryEquiv.norm_map]
  have hvB : ‖v‖ ≤ B * ‖w‖ := hv.trans
    (mul_le_mul_of_nonneg_right (by dsimp [B] <;> linarith) (norm_nonneg w))
  have hsq : ‖v‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 ≤ (B * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvB 2
      _ = _ := mul_pow B ‖w‖ 2
  rw [linearPullbackCoefficient_quadratic]
  change (lam / B ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (A (L x) w) w
  calc
    _ ≤ (lam / B ^ 2) * (B ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hlam (sq_nonneg _))
    _ = lam * ‖w‖ ^ 2 := by field_simp
    _ ≤ _ := hell w

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RawCellMoore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

theorem cellGradient_comp_raw {m : ℕ} {u : OAI.Analysis.PDE.Variational.CellVectors m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (rawCellEuclidean m x)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ rawCellEuclidean m) x = gradient u (rawCellEuclidean m x) := by
  apply PiLp.ext
  intro i
  have hi : OAI.Analysis.PDE.Variational.cellGradient (u ∘ rawCellEuclidean m) x i =
      fderiv ℝ u (rawCellEuclidean m x) (EuclideanSpace.single i 1) :=
    cellGradient_comp_reindex (Equiv.refl (Fin (m + 1))) hu i
  rw [hi]
  change fderiv ℝ u (rawCellEuclidean m x) (EuclideanSpace.single i 1) = _
  simpa only [EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using
    (inner_gradient_left (f := u) (x := rawCellEuclidean m x)
      (y := EuclideanSpace.single i 1)).symm

theorem classicalDivergence_comp_raw {m : ℕ}
    {H : OAI.Analysis.PDE.Variational.CellVectors m → OAI.Analysis.PDE.Variational.CellVectors m} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hH : DifferentiableAt ℝ H (rawCellEuclidean m x)) :
    OAI.Analysis.PDE.Weak.classicalDivergence (H ∘ rawCellEuclidean m) x = indexedDivergence H (rawCellEuclidean m x) := by
  have hh := classicalDivergence_reindex (Equiv.refl (Fin (m + 1))) hH
  have he : (fun y ↦ coordinateReindex (Equiv.refl (Fin (m + 1))).symm
      (H (cellEuclideanReindex (Equiv.refl (Fin (m + 1))) y))) = H ∘ rawCellEuclidean m := rfl
  rw [he] at hh
  exact hh

section Coefficients
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem contDiff_rawCellCoefficient (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    {A : F → F →L[ℝ] F} {k : ℕ∞ω} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (rawCellCoefficient L A) :=
  (contDiff_linearPullbackCoefficient L hA).comp (rawCellEuclidean m).contDiff

theorem rawCellCoefficient_flux (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {u : F → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellPhysicalEquiv L x)) :
    rawCellCoefficient L A x (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) x) =
      L.symm (A (cellPhysicalEquiv L x) (gradient u (cellPhysicalEquiv L x))) := by
  have hcomp : u ∘ cellPhysicalEquiv L = (u ∘ L) ∘ rawCellEuclidean m := rfl
  have hu' : DifferentiableAt ℝ u (L (rawCellEuclidean m x)) := hu
  have huL : DifferentiableAt ℝ (u ∘ L) (rawCellEuclidean m x) :=
    hu'.comp _ L.differentiableAt
  rw [hcomp, cellGradient_comp_raw huL]
  exact linearPullbackCoefficient_flux L A hu

theorem rawCellCoefficient_elliptic (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A (cellPhysicalEquiv L x) z) z)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    (lam / (‖L.toContinuousLinearMap‖ + 1) ^ 2) * ‖v‖ ^ 2 ≤
      inner ℝ (rawCellCoefficient L A x v) v :=
  linearPullbackCoefficient_elliptic L A hlam hell v

end Coefficients

/-- The complete raw-cell to physical-coordinate identity for the actual
Moore operator. Both the coordinate norm change and the arbitrary lattice
linear map have been accounted for. -/
theorem rawCell_moore_flux_divergence {m n : ℕ}
    (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4)
    {ψ u : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y
      (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (cellPhysicalEquiv L x) := by
  let A := fun z ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z)
  let H := fun y : OAI.Analysis.PDE.Variational.CellVectors m ↦ L.symm (indexedFlux A u (L y))
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  have hH : ContDiff ℝ 1 H :=
    L.symm.contDiff.comp ((contDiff_indexedFlux hA hu).comp L.contDiff)
  have he : (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) = H ∘ rawCellEuclidean m := by
    funext y
    rw [rawCellCoefficient_flux L _ (hu.differentiable (by norm_num) _),
      ← indexedFlux_eq_matrix_gradient A u]
    rfl
  change OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) x = _
  rw [he, classicalDivergence_comp_raw (hH.differentiable one_ne_zero _)]
  change indexedDivergence (fun y ↦ L.symm (indexedFlux A u (L y))) _ = _
  rw [indexedDivergence_linear_pullback L
    ((contDiff_indexedFlux hA hu).differentiable one_ne_zero _)]
  exact moore_flux_divergence hψ hu _

theorem moore_linearization_of_rawCell_equation {m n : ℕ}
    (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4)
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hv : ContDiff ℝ 2 v) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} {g : ℝ}
    (heq : -OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = -g) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
      (v ∘ (cellPhysicalEquiv L).symm) (cellPhysicalEquiv L x) = g := by
  have hu := hv.comp (cellPhysicalEquiv L).symm.contDiff
  have hc : (v ∘ (cellPhysicalEquiv L).symm) ∘ cellPhysicalEquiv L = v := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h := rawCell_moore_flux_divergence L hψ hu x
  rw [hc] at h
  exact h.symm.trans (neg_injective heq)

end OAI.Analysis.PDE.Dirichlet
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

theorem coordinateWrap_eq_add_shift (J : Finset (Fin (m+1))) (a L x : CellCoordinates m) :
    coordinateWrap J a L x =
      x+coordinatePeriodShift J L (fun i ↦ -⌊(x i-a i)/L i⌋) := by
  ext i
  by_cases hi : i∈J
  · change (if i∈J then _ else _) = x i+(if hi : i∈J then _ else _)
    simp [hi, sub_eq_add_neg]
  · change (if i∈J then _ else _) = x i+(if hi : i∈J then _ else _)
    simp [hi]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodicRepresentative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem periodicRepresentative_periodic {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) (z : J→ℤ) (x : CellCoordinates m) :
    periodicRepresentative J a b f (x+coordinatePeriodShift J (b-a) z)=
      periodicRepresentative J a b f x := by
  simp only [periodicRepresentative,Function.comp_apply,
    coordinateWrap_periodic J a (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))]

theorem periodicCellPullback_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    periodicCellPullback J a b c d hL hlen ha hb f =ᵐ[volume.restrict (Icc c d)]
      periodicRepresentative J a b f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)

theorem periodicCellPullback_continuous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→H) (hf : Continuous f)
    (hp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    periodicCellPullback J a b c d hL hlen ha hb (cellToL2 a b f hf)=cellToL2 c d f hf := by
  apply Lp.ext
  have hmap := measurePreserving_coordinateWrap J a b c d hL hlen ha hb
  filter_upwards [periodicCellPullback_ae J a b c d hL hlen ha hb (cellToL2 a b f hf),
    hmap.quasiMeasurePreserving.ae (memLp_continuous_cell a b hf).coeFn_toLp,
    (memLp_continuous_cell c d hf).coeFn_toLp] with x hx hy hz
  rw [hx]
  change cellToL2 c d f hf x=f x at hz
  rw [hz]
  change cellToL2 a b f hf (coordinateWrap J a (b-a) x)=f x
  change cellToL2 a b f hf (coordinateWrap J a (b-a) x)=f (coordinateWrap J a (b-a) x) at hy
  rw [hy,coordinateWrap_eq_add_shift,hp]

theorem periodicCellIsometry_gradient_pullback
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    (periodicCellIsometry J a b c d hL hlen ha hb Ω u).val =
      periodicCellPullback J a b c d hL hlen ha hb u.val := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let B := periodicCellPullback (H := CellVectors m) J a b c d hL hlen ha hb
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    (continuous_subtype_val.comp T.continuous) (B.continuous.comp continuous_subtype_val)
    (funext fun φ ↦ by
      simp only [Function.comp_apply]
      change (periodicCellIsometry J a b c d hL hlen ha hb Ω
        (periodicTestEmbedding a b Ω _ φ)).val = _
      rw [periodicCellIsometry_test]
      exact (periodicCellPullback_continuous J a b c d hL hlen ha hb
        (cellGradient φ) (continuous_cellGradient (periodicTest_contDiff_one φ))
        (fun z x ↦ cellGradient_periodic (φ.property.2.2 _ ⟨z,rfl⟩) x)).symm)
  exact congrFun heq u

theorem periodicCellIsometry_value_pullback
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hcd : c≤d)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (hface' : ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    periodicValue c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u) =
      periodicCellPullback J a b c d hL hlen ha hb (periodicValue a b Ω _ u) := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let B := periodicCellPullback (H := ℝ) J a b c d hL hlen ha hb
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    ((periodicValue c d Ω _).continuous.comp T.continuous)
    (B.continuous.comp (periodicValue a b Ω _).continuous)
    (funext fun φ ↦ by
      simp only [Function.comp_apply]
      change periodicValue c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω
        (periodicTestEmbedding a b Ω _ φ)) = _
      rw [periodicCellIsometry_test,periodicValue_test c d hcd Ω _ k hface',
        periodicValue_test a b hab Ω _ k hface]
      exact (periodicCellPullback_continuous J a b c d hL hlen ha hb φ.val
        (periodicTest_contDiff φ).continuous (fun z x ↦ φ.property.2.2 _ ⟨z,rfl⟩ x)).symm)
  exact congrFun heq u

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ShiftedGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem coordinatePeriodShift_not_mem (J : Finset (Fin (m+1))) (L : CellCoordinates m)
    (z : J→ℤ) {i : Fin (m+1)} (hi : i∉J) : coordinatePeriodShift J L z i=0 := by
  change (if hi : i∈J then (z ⟨i,hi⟩:ℝ)*L i else 0)=0
  simp [hi]

theorem exists_translate_in_cell (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (x : CellCoordinates m) (hx : x∈transverseBox J a b) :
    ∃ z : J→ℤ, x+coordinatePeriodShift J (b-a) z ∈ Icc a b := by
  let z : J→ℤ := fun i ↦
    (unique_integer_shift (a i) (x i) (b i-a i) (sub_pos.mpr (hL i i.property))).choose
  have hz (i : J) : a i ≤ (z i:ℝ)*(b i-a i)+x i ∧
      (z i:ℝ)*(b i-a i)+x i<a i+(b i-a i) :=
    (unique_integer_shift (a i) (x i) (b i-a i) (sub_pos.mpr (hL i i.property))).choose_spec.1
  refine ⟨z, ?_, ?_⟩ <;> intro i <;> by_cases hi : i∈J
  · simpa only [Pi.add_apply, coordinatePeriodShift_apply J (b-a) z ⟨i,hi⟩,
      Pi.sub_apply, add_comm] using (hz ⟨i,hi⟩).1
  · simpa only [Pi.add_apply, coordinatePeriodShift_not_mem J (b-a) z hi, add_zero] using (hx i hi).1
  · have h := (hz ⟨i,hi⟩).2.le
    simpa only [Pi.add_apply, coordinatePeriodShift_apply J (b-a) z ⟨i,hi⟩,
      Pi.sub_apply, add_sub_cancel, add_comm] using h
  · simpa only [Pi.add_apply, coordinatePeriodShift_not_mem J (b-a) z hi, add_zero] using (hx i hi).2

theorem coordinate_translate_mem_iff (J : Finset (Fin (m+1))) (L : CellCoordinates m)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J L z ∈ Ω → x∈Ω)
    (z : J→ℤ) (x : CellCoordinates m) :
    x+coordinatePeriodShift J L z ∈ Ω ↔ x∈Ω := by
  refine ⟨hΩ z x, ?_⟩
  intro hx
  apply hΩ (-z) (x+coordinatePeriodShift J L z)
  simpa only [map_neg, add_neg_cancel_right] using hx

theorem face_condition_shifted_cell (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hL : ∀ i∈J, a i<b i)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z ∈ Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω) :
    ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω := by
  intro y hy hyo
  let x : CellCoordinates m := k.insertNth (d k) y
  have hx : x∈transverseBox J a b := by
    intro i hi
    by_cases hik : i=k
    · subst i
      simp only [x, Fin.insertNth_apply_same, hb k hk]
      exact ⟨hab k,le_rfl⟩
    · obtain ⟨j,rfl⟩ := i.exists_succAbove_eq hik
      simpa only [x, Fin.insertNth_apply_succAbove, Function.comp_apply, ha _ hi, hb _ hi] using
        And.intro (hy.1 j) (hy.2 j)
  obtain ⟨z,hz⟩ := exists_translate_in_cell J a b hL x hx
  let w := x+coordinatePeriodShift J (b-a) z
  have hwk : w k=b k := by
    simp [w,x,coordinatePeriodShift_not_mem J (b-a) z hk,hb k hk]
  have hy' : (fun i ↦ w (k.succAbove i)) ∈ Icc (a∘k.succAbove) (b∘k.succAbove) :=
    ⟨fun i ↦ hz.1 _,fun i ↦ hz.2 _⟩
  have hw : w∈Ω := (coordinate_translate_mem_iff J (b-a) Ω hΩ z x).mpr hyo
  apply hface _ hy'
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  ext i
  by_cases hi : i=k
  · subst i
    simpa using hwk.symm
  · obtain ⟨j,rfl⟩ := i.exists_succAbove_eq hi
    simp

/-- Every point strictly inside the transverse box lies inside a shifted
fundamental cell, including points on any seam of the original cell. -/
theorem exists_centered_periodic_cell (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hab : a≤b) (hL : ∀ i∈J, a i<b i) (x : CellCoordinates m)
    (hx : ∀ i, i∉J → a i<x i ∧ x i<b i) :
    ∃ c d : CellCoordinates m, c≤d ∧ d-c=b-a ∧
      (∀ i, i∉J → c i=a i) ∧ (∀ i, i∉J → d i=b i) ∧ x∈cellInterior c d := by
  let c : CellCoordinates m := fun i ↦ if i∈J then x i-(b i-a i)/2 else a i
  let d : CellCoordinates m := fun i ↦ if i∈J then x i+(b i-a i)/2 else b i
  refine ⟨c,d,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i∈J
    · simp only [c,d,ite_eq_left hi]
      have := hL i hi
      linarith
    · simpa only [c,d,ite_eq_right hi] using hab i
  · ext i
    by_cases hi : i∈J <;> simp [c,d,hi]
  · intro i hi; simp only [c,ite_eq_right hi]
  · intro i hi; simp only [d,ite_eq_right hi]
  · intro i
    by_cases hi : i∈J
    · simp only [c,d,ite_eq_left hi]
      have := hL i hi
      constructor <;> linarith
    · simpa only [c,d,ite_eq_right hi] using hx i hi

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodicLocalL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem memLp_periodicRepresentative_cell {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (periodicRepresentative J a b f) 2 (volume.restrict (Icc c d)) :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)

theorem locallyIntegrableOn_periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (f : Lp H 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn (periodicRepresentative J a b f) (transverseInterior J a b) volume := by
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  let : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    ⟨by simpa using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Icc c d) < ⊤)⟩
  refine ⟨Icc c d, ?_, ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset ((isOpen_cellInterior c d).mem_nhds hxc)
      (cellInterior_subset_Icc c d))
  · exact (memLp_periodicRepresentative_cell J a b c d hL hlen ha hb f).integrable (by norm_num)

theorem memLp_periodicFlux_cell
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M : ℝ} (hAM : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤M)
    (g : Lp (CellVectors m) 2 (volume.restrict (Icc a b))) :
    MemLp (fun x ↦ A x (periodicRepresentative J a b g x)) 2 (volume.restrict (Icc c d)) := by
  apply MemLp.ae_eq ?_ (OAI.Analysis.PDE.Dirichlet.coefficient_memLp A hA hAM
    (periodicCellPullback J a b c d hL hlen ha hb g))
  filter_upwards [periodicCellPullback_ae J a b c d hL hlen ha hb g] with x hx
  rw [hx]

theorem locallyIntegrableOn_periodicFlux
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M : ℝ} (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M)
    (g : Lp (CellVectors m) 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn (fun x ↦ A x (periodicRepresentative J a b g x))
      (transverseInterior J a b) volume := by
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  let : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    ⟨by simpa using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Icc c d) < ⊤)⟩
  refine ⟨Icc c d, ?_, ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset ((isOpen_cellInterior c d).mem_nhds hxc)
      (cellInterior_subset_Icc c d))
  · exact (memLp_periodicFlux_cell J a b c d hL hlen ha hb A hA.restrict
      (ae_restrict_of_ae hAM) g).integrable (by norm_num)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
theorem latticeCellEquiv_symm_apply (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : E) (i : Fin (m + 1)) :
    (latticeCellEquiv e b c d).symm x i = (b.prod c).repr (e x) (d i) := by
  change ((b.prod c).reindex d.symm).equivFun (e x) i = _
  simp only [Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.symm_symm]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
theorem latticeCellEquiv_inl_repr (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : ι) :
    b.repr (e (latticeCellEquiv e b c d x)).1 i = x (d.symm (Sum.inl i)) := by
  have h := latticeCellEquiv_symm_apply e b c d (latticeCellEquiv e b c d x)
    (d.symm (Sum.inl i))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Equiv.apply_symm_apply,
    Basis.prod_repr_inl] using h.symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
theorem latticeCellEquiv_inr_repr (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : κ) :
    c.repr (e (latticeCellEquiv e b c d x)).2 i = x (d.symm (Sum.inr i)) := by
  have h := latticeCellEquiv_symm_apply e b c d (latticeCellEquiv e b c d x)
    (d.symm (Sum.inr i))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Equiv.apply_symm_apply,
    Basis.prod_repr_inr] using h.symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
/-- A raw coordinate period becomes a vector of the original physical
lattice, with exactly zero transverse component. -/
theorem latticeCellEquiv_period (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    (L : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (z : latticeCellIndices d → ℤ) :
    ∃ l : Submodule.span ℤ (Set.range b),
      e (latticeCellEquiv e b c d (OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
        ((l : P), 0) := by
  classical
  let w : ι → ℤ := fun i ↦ z ⟨d.symm (Sum.inl i), inl_mem_latticeCellIndices d i⟩
  let l : P := ∑ i, w i • b i
  have hl : l ∈ Submodule.span ℤ (Set.range b) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨⟨l, hl⟩, Prod.ext ?_ ?_⟩
  · apply b.equivFun.injective
    funext i
    change b.repr _ i = b.repr l i
    rw [latticeCellEquiv_inl_repr]
    have he : l = b.equivFun.symm (fun i ↦ (w i : ℝ)) := by
      simp only [l, Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]
    rw [he]
    change OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z (d.symm (Sum.inl i)) =
      b.equivFun (b.equivFun.symm (fun i ↦ (w i : ℝ))) i
    rw [LinearEquiv.apply_symm_apply]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, hL _ (inl_mem_latticeCellIndices d i), w]
  · apply c.equivFun.injective
    funext i
    change c.repr _ i = c.repr 0 i
    rw [latticeCellEquiv_inr_repr]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, inr_not_mem_latticeCellIndices]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem LatticePeriodic.comp_latticeCellEquiv {W : Type*}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : E → W}
    (hf : LatticePeriodic e b f) (c : Basis κ ℝ V)
    (d : Fin (m + 1) ≃ ι ⊕ κ) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (z : latticeCellIndices d → ℤ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    f (latticeCellEquiv e b c d (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
      f (latticeCellEquiv e b c d x) := by
  obtain ⟨l, hl⟩ := latticeCellEquiv_period e b c d L hL z
  have he : latticeCellEquiv e b c d
      (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) =
      e.symm ((e (latticeCellEquiv e b c d x)).1 + (l : P),
        (e (latticeCellEquiv e b c d x)).2) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add, map_add, hl]
    apply Prod.ext <;> simp
  rw [he]
  exact hf _ l

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
/-- Every physical lattice translation arises from an integer raw-cell
translation. This converse is needed to return a periodic solution. -/
theorem latticeCellEquiv_period_surjective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    (L : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (l : Submodule.span ℤ (Set.range b)) :
    ∃ z : latticeCellIndices d → ℤ,
      e (latticeCellEquiv e b c d (OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
        ((l : P), 0) := by
  classical
  have hw : ∀ i, ∃ z : ℤ, (z : ℝ) = b.repr (l : P) i := by
    intro i
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ (l : P)).mp l.property i
    exact ⟨z, hz⟩
  choose w hw using hw
  let z : latticeCellIndices d → ℤ := fun i ↦ Sum.elim w (fun _ ↦ 0) (d i)
  refine ⟨z, Prod.ext ?_ ?_⟩
  · apply b.equivFun.injective
    funext i
    change b.repr _ i = b.repr (l : P) i
    rw [latticeCellEquiv_inl_repr, ← hw i]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, hL _ (inl_mem_latticeCellIndices d i), z]
  · apply c.equivFun.injective
    funext i
    change c.repr _ i = c.repr 0 i
    rw [latticeCellEquiv_inr_repr]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, inr_not_mem_latticeCellIndices]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem latticePeriodic_of_coordinate_periodic {W : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (c : Basis κ ℝ V)
    (d : Fin (m + 1) ≃ ι ⊕ κ) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ latticeCellIndices d, L i = 1) {v : OAI.Analysis.PDE.Variational.CellCoordinates m → W}
    (hv : ∀ z x, v (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) = v x) :
    LatticePeriodic e b (v ∘ (latticeCellEquiv e b c d).symm) := by
  intro x l
  obtain ⟨z, hz⟩ := latticeCellEquiv_period_surjective e b c d L hL l
  have he : latticeCellEquiv e b c d
      ((latticeCellEquiv e b c d).symm x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) =
      e.symm ((e x).1 + (l : P), (e x).2) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add,
      ContinuousLinearEquiv.apply_symm_apply, map_add, hz]
    apply Prod.ext <;> simp
  change v ((latticeCellEquiv e b c d).symm _) = v ((latticeCellEquiv e b c d).symm x)
  rw [← he, ContinuousLinearEquiv.symm_apply_apply]
  exact hv z _

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeCellGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
theorem latticeCellLower_le_upper (d : Fin (m + 1) ≃ ι ⊕ κ) {R : ℝ} (hR : 0 < R) :
    latticeCellLower d R ≤ latticeCellUpper d R := by
  intro i
  simp only [latticeCellLower, latticeCellUpper]
  split_ifs <;> linarith

omit [Fintype ι] [Fintype κ] in
theorem latticeCell_period_length (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ)
    (i : Fin (m + 1)) (hi : i ∈ latticeCellIndices d) :
    (latticeCellUpper d R - latticeCellLower d R) i = 1 := by
  have hid : (d i).isLeft := by simpa [latticeCellIndices] using hi
  simp [latticeCellUpper, latticeCellLower, hid]

omit [Fintype ι] [Fintype κ] in
theorem latticeCell_period_pos (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ)
    (i : Fin (m + 1)) (hi : i ∈ latticeCellIndices d) :
    latticeCellLower d R i < latticeCellUpper d R i := by
  have := latticeCell_period_length d R i hi
  change latticeCellUpper d R i - latticeCellLower d R i = 1 at this
  linarith

omit [FiniteDimensional ℝ P] [Fintype ι] in
/-- Compactness in the transverse factor supplies a strict cell margin.
The periodic coordinates keep unit periods, regardless of this radius. -/
theorem exists_latticeCell_transverse_bound (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ}
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) :
    ∃ R : ℝ, 0 < R ∧
      {x | r (latticeCellEquiv e b c d x) ≤ 0} ⊆
        OAI.Analysis.PDE.Variational.transverseInterior (latticeCellIndices d) (latticeCellLower d R) (latticeCellUpper d R) := by
  obtain ⟨R, hR, hRC⟩ :=
    (hC.image c.equivFun.toContinuousLinearEquiv.continuous).isBounded.exists_pos_norm_lt
  refine ⟨R, hR, ?_⟩
  intro x hx i hi
  have hnot : ¬(d i).isLeft := by simpa [latticeCellIndices] using hi
  obtain ⟨j, hj⟩ : ∃ j : κ, d i = Sum.inr j := by
    cases hd : d i with
    | inl j => simp [hd] at hnot
    | inr j => exact ⟨j, rfl⟩
  have hi' : d.symm (Sum.inr j) = i := by rw [← hj, Equiv.symm_apply_apply]
  have hnorm : ‖c.equivFun (e (latticeCellEquiv e b c d x)).2‖ < R :=
    hRC _ ⟨_, hbounded _ hx, rfl⟩
  have hcoord : |x i| < R := by
    have h := (norm_le_pi_norm (c.equivFun (e (latticeCellEquiv e b c d x)).2) j).trans_lt hnorm
    change ‖c.repr (e (latticeCellEquiv e b c d x)).2 j‖ < R at h
    rwa [latticeCellEquiv_inr_repr, hi', Real.norm_eq_abs] at h
  simpa [latticeCellLower, latticeCellUpper, hj] using abs_lt.mp hcoord

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Bilinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- Polarization identifies the entire variational pairing, not only its
quadratic symbol, with the actual real derivative operator. -/
theorem mooreRealMatrix_bilinear {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v w : CoordinateSpace n 4) :
    (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (w : Fin n × Fin 4 → ℝ)) =
      inner ℝ v (detRealOperator A w) := by
  have hv := mooreRealMatrix_dotProduct A v
  have hw := mooreRealMatrix_dotProduct A w
  have hs := mooreRealMatrix_dotProduct A (v + w)
  simp only [star_trivial] at hv hw hs
  change ((v : Fin n × Fin 4 → ℝ) + (w : Fin n × Fin 4 → ℝ)) ⬝ᵥ
    (mooreRealMatrix A *ᵥ ((v : Fin n × Fin 4 → ℝ) + (w : Fin n × Fin 4 → ℝ))) =
      inner ℝ (v + w) (detRealOperator A (v + w)) at hs
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, map_add,
    inner_add_left, inner_add_right] at hs
  have hm : (v : Fin n × Fin 4 → ℝ) ⬝ᵥ mooreRealMatrix A *ᵥ (w : Fin n × Fin 4 → ℝ) =
      (w : Fin n × Fin 4 → ℝ) ⬝ᵥ mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (mooreRealMatrix_isSymm A).eq, dotProduct_comm]
  have ht : inner ℝ w (detRealOperator A v) = inner ℝ v (detRealOperator A w) := by
    calc
      inner ℝ w (detRealOperator A v) = inner ℝ (detRealOperator A v) w :=
        real_inner_comm _ _
      _ = _ := detRealOperator_isSymmetric A v w
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_CoefficientMooreSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.Coefficients

/-- The matrix coefficient used by the weak solver is exactly the actual
real linearization operator, with no normalization factor. -/
theorem toEuclideanCLM_mooreRealMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A) =
      detRealOperator A := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro w
  simpa only [Matrix.inner_toEuclideanCLM,star_trivial] using mooreRealMatrix_bilinear A w v

theorem contDiff_toEuclideanCLM_mooreRealMatrix (n : ℕ) (q : ℕ∞ω) :
    ContDiff ℝ q (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
      Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A)) := by
  simpa only [toEuclideanCLM_mooreRealMatrix] using contDiff_detRealOperator n q

/-- Genuine smoothness of the concrete coefficient field of a smooth
potential, in the operator norm used by the variational solver. -/
theorem contDiff_smooth_mooreCoefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) :=
  (contDiff_toEuclideanCLM_mooreRealMatrix n ∞).comp (OAI.Analysis.Calculus.Coefficients.contDiff_quaternionHessian_smooth hψ)

variable {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- A single smooth admissible periodic potential has a uniformly elliptic
concrete matrix coefficient on an open neighborhood of the entire closed
periodic domain. Only the transverse fundamental-cell geometry is compact. -/
theorem smooth_mooreCoefficient_elliptic_neighborhood
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ O : Set (CoordinateSpace n 4), ∃ lam : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧
      ∀ x ∈ O, ∀ v : CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v
          (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
            (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) v) := by
  let A := fun x ↦ detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let S := latticeSublevelCell e b K r
  have hS : IsCompact S := isCompact_latticeSublevelCell e b hK hr
  have hAc : Continuous A :=
    (contDiff_detRealOperator n ∞).continuous.comp (OAI.Analysis.Calculus.Coefficients.contDiff_quaternionHessian_smooth hψ).continuous
  have hAp : LatticePeriodic e b A := (hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp detRealOperator
  obtain ⟨lam,hlam,hell⟩ := OAI.Analysis.Calculus.Coefficients.compact_positive_cofactor_lower hn hS ψ (hψ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (fun x hx ↦ hpos x hx.2)
  have hc : TendstoUniformlyOn (fun _ : ℕ ↦ A) A atTop (cthickening 1 S) := by
    refine (Metric.tendstoUniformlyOn_iff (α := CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4)).mpr ?_
    intro ε hε
    exact Eventually.of_forall (fun j x hx ↦ by simpa using hε)
  obtain ⟨O,hO,hDO,N,hN⟩ := OAI.Analysis.Calculus.Coefficients.periodic_elliptic_neighborhood e b A hAc (fun _ : ℕ ↦ A)
    (fun _ ↦ hAp) hS (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    hc hlam hell
  refine ⟨O,lam/2,hO,hDO,by positivity,?_⟩
  intro x hx v
  simpa only [toEuclideanCLM_mooreRealMatrix] using hN N le_rfl x hx v

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_TestDecomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff Manifold
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- A compact smooth test splits into finitely many compact smooth tests
subordinate to any open covering of its support. -/
theorem smooth_test_decomposition {ι : Type*}
    (U : ι→Set (CellCoordinates m)) (hU : ∀ i, IsOpen (U i))
    (φ : CellCoordinates m→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, ∃ ψ : s→CellCoordinates m→ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i)⊆U i) ∧
      φ=fun x ↦ ∑ i, ψ i x := by
  classical
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i:s, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,CellCoordinates m)) (isClosed_tsupport φ) (fun i:s ↦ U i) (fun i ↦ hU i) hcover'
  let ψ : s→CellCoordinates m→ℝ := fun i x ↦ ρ i x*φ x
  refine ⟨s,ψ,?_,?_⟩
  · intro i
    have hi : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact ⟨hi.mul hφ,hc.mul_left,(tsupport_mul_subset_left).trans (hρ i)⟩
  · funext x
    change φ x=∑ i:s, ρ i x*φ x
    rw [← Finset.sum_mul]
    by_cases hx : φ x=0
    · simp only [hx,mul_zero]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hx)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum,one_mul]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_EquationLocality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

theorem integrable_test_pairing {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} (hH : LocallyIntegrableOn H Ω volume)
    (φ : CellCoordinates m→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x ↦ inner ℝ (H x) (cellGradient φ x)) volume := by
  have hi := hH.integrableOn_compact_subset hs hc
  have hg := continuous_cellGradient (hφ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hon : IntegrableOn (fun x ↦ inner ℝ (H x) (cellGradient φ x)) (tsupport φ) := by
    apply (hi.norm.mul_const C).mono'
      (hi.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  by_contra hnot
  exact hx (by simp [cellGradient_zero_off_tsupport hnot])

theorem integrable_test_load {Ω : Set (CellCoordinates m)}
    {f : CellCoordinates m→ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (φ : CellCoordinates m→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x ↦ f x*φ x) volume := by
  have hi := hf.integrableOn_compact_subset hs hc
  have hon := hi.mul_continuousOn hφ.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  exact subset_tsupport φ ((mul_ne_zero_iff.mp hx).2)

theorem cellGradient_sum {ι : Type*} [Fintype ι]
    (ψ : ι→CellCoordinates m→ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i)) (x : CellCoordinates m) :
    cellGradient (fun y ↦ ∑ i, ψ i y) x = ∑ i, cellGradient (ψ i) x := by
  ext j
  simp only [cellGradient_apply, fderiv_fun_sum (fun i _ ↦ hψ i x)]
  simp

theorem weakEquation_of_open_cover {ι : Type*} {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} {f : CellCoordinates m→ℝ}
    (hH : LocallyIntegrableOn H Ω volume) (hf : LocallyIntegrableOn f Ω volume)
    (U : ι→Set (CellCoordinates m)) (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, U i⊆Ω) (hcover : Ω⊆⋃ i,U i)
    (hweak : ∀ i, OAI.Analysis.PDE.Weak.WeakDivergenceEquation (U i) H f) : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f := by
  classical
  intro φ hφ hc hs
  obtain ⟨s,ψ,hψ,heq⟩ := smooth_test_decomposition U hU φ hφ hc (hs.trans hcover)
  have hgrad (x : CellCoordinates m) : cellGradient φ x=∑ i, cellGradient (ψ i) x := by
    rw [heq]
    exact cellGradient_sum ψ (fun i ↦ (hψ i).1.differentiable (by simp)) x
  have hi (i : s) : Integrable (fun x ↦ inner ℝ (H x) (cellGradient (ψ i) x)) volume :=
    integrable_test_pairing hH _ (hψ i).1 (hψ i).2.1 ((hψ i).2.2.trans (hsub i))
  have hj (i : s) : Integrable (fun x ↦ f x*ψ i x) volume :=
    integrable_test_load hf _ (hψ i).1.continuous (hψ i).2.1 ((hψ i).2.2.trans (hsub i))
  calc
    _ = ∫ x, ∑ i:s, inner ℝ (H x) (cellGradient (ψ i) x) := by
      congr 1
      funext x
      rw [hgrad]
      exact inner_sum Finset.univ (fun i:s ↦ cellGradient (ψ i) x) (H x)
    _ = ∑ i:s, ∫ x, inner ℝ (H x) (cellGradient (ψ i) x) :=
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hi i)
    _ = ∑ i:s, ∫ x, f x*ψ i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact hweak i _ (hψ i).1 (hψ i).2.1 (hψ i).2.2
    _ = ∫ x, ∑ i:s, f x*ψ i x := (MeasureTheory.integral_finsetSum _ (fun i _ ↦ hj i)).symm
    _ = _ := by
      congr 1
      funext x
      rw [← Finset.mul_sum,← congrFun heq x]

theorem weakEquation_of_local {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} {f : CellCoordinates m→ℝ}
    (hH : LocallyIntegrableOn H Ω volume) (hf : LocallyIntegrableOn f Ω volume)
    (hloc : ∀ x∈Ω, ∃ U, IsOpen U ∧ x∈U ∧ U⊆Ω ∧ OAI.Analysis.PDE.Weak.WeakDivergenceEquation U H f) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f := by
  choose U hU hmem hsub hweak using fun x:Ω ↦ hloc x x.property
  apply weakEquation_of_open_cover hH hf U hU hsub _ hweak
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CellEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem testGradientMap_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (φ : PeriodicTests Ω P) :
    (fun x ↦ testGradientMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)] cellGradient φ :=
  (memLp_continuous_cell a b (continuous_cellGradient (periodicTest_contDiff_one φ))).coeFn_toLp

theorem testCoefficientPairing_eq (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ : PeriodicTests Ω P) (u : PeriodicH10 a b Ω P) :
    testCoefficientPairing a b Ω P A hA hM hAM φ u =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
  calc
    _ = OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM (testGradientMap a b Ω P φ) u.val := rfl
    _ = ∫ x in Icc a b, inner ℝ (testGradientMap a b Ω P φ x) (A x (u.val x)) :=
      OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral A hA hM hAM _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [testGradientMap_ae a b Ω P φ] with x hx
      rw [hx]

theorem testCoefficientPairing_test (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ ψ : PeriodicTests Ω P) :
    testCoefficientPairing a b Ω P A hA hM hAM φ (periodicTestEmbedding a b Ω P ψ) =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (cellGradient ψ x)) := by
  rw [testCoefficientPairing_eq]
  apply integral_congr_ae
  filter_upwards [testGradientMap_ae a b Ω P ψ] with x hx
  change inner ℝ (cellGradient φ x) (A x (testGradientMap a b Ω P ψ x)) = _
  rw [hx]

theorem periodicCellIsometry_pairing
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    (∫ x in Icc c d, inner ℝ (cellGradient φ x)
      (A x ((periodicCellIsometry J a b c d hL hlen ha hb Ω u).val x))) =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let F := testCoefficientPairing c d Ω _ A hAc hN hAN φ
  let G := testCoefficientPairing a b Ω _ A hAa hM hAM φ
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    (F.continuous.comp T.continuous) G.continuous (funext fun ψ ↦ by
      simp only [Function.comp_apply]
      change testCoefficientPairing c d Ω _ A hAc hN hAN φ
        (periodicCellIsometry J a b c d hL hlen ha hb Ω (periodicTestEmbedding a b Ω _ ψ)) =
        testCoefficientPairing a b Ω _ A hAa hM hAM φ (periodicTestEmbedding a b Ω _ ψ)
      rw [periodicCellIsometry_test, testCoefficientPairing_test, testCoefficientPairing_test]
      apply (periodic_cell_integral_eq J a b c d hL hlen ha hb _ _).symm
      intro z x
      rw [hAp, cellGradient_periodic (φ.property.2.2 _ ⟨z,rfl⟩),
        cellGradient_periodic (ψ.property.2.2 _ ⟨z,rfl⟩)])
  have hu := congrFun heq u
  change testCoefficientPairing c d Ω _ A hAc hN hAN φ (T u) =
    testCoefficientPairing a b Ω _ A hAa hM hAM φ u at hu
  simpa only [testCoefficientPairing_eq] using hu

/-- The same periodic weak solution solves the weak equation in every shifted
fundamental cell, including cells whose interiors cross the original seams. -/
theorem periodicCellIsometry_weak_test
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : CellCoordinates m→ℝ) (hfp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x)
    (φ : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    (∫ x in Icc c d, inner ℝ (cellGradient φ x)
      (A x ((periodicCellIsometry J a b c d hL hlen ha hb Ω u).val x))) =
      ∫ x in Icc c d, f x*φ.val x := by
  rw [periodicCellIsometry_pairing J a b c d hL hlen ha hb Ω A hAa hAc hM hN hAM hAN hAp,
    hu φ]
  apply periodic_cell_integral_eq J a b c d hL hlen ha hb
  intro z x
  rw [hfp, φ.property.2.2 _ ⟨z,rfl⟩]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodicEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

/-- The single explicit periodic gradient solves the actual PDE on every
shifted open cell, not merely on the original fundamental-cell interior. -/
theorem periodicRepresentative_equation_on_cell
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : CellCoordinates m→ℝ) (hf : MemLp f 2 (volume.restrict (Icc c d)))
    (hfp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior c d)
      (fun x ↦ A x (periodicRepresentative J a b u.val x)) f := by
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  have hv : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc c d, inner ℝ (cellGradient φ x) (A x (v.val x))) =
        ∫ x in Icc c d, hf.toLp f x*φ.val x := by
    intro φ
    rw [periodicCellIsometry_weak_test J a b c d hL hlen ha hb Ω A hAa hAc hM hN
      hAM hAN hAp f hfp u hu]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hLc : ∀ i∈J, c i<d i := by
    intro i hi
    have heq := congrFun hlen i
    simp only [Pi.sub_apply] at heq
    linarith [hL i hi]
  have hΩc : ∀ z x, x+coordinatePeriodShift J (d-c) z∈Ω → x∈Ω := by
    simpa only [hlen] using hΩ
  have hloc : ∀ (w : PeriodicH10 c d Ω (coordinatePeriodSet J (b-a))),
      (∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
        (∫ x in Icc c d, inner ℝ (cellGradient φ x) (A x (w.val x))) =
          ∫ x in Icc c d, hf.toLp f x * φ.val x) →
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior c d)
        (coefficientCellFlux c d Ω (coordinatePeriodSet J (b-a)) A hAc hN hAN w)
        (cellZeroExtension c d (hf.toLp f)) := by
    rw [← hlen]
    exact coefficientCellFlux_localEquation J c d hLc Ω hΩc A hAc hN hAN (hf.toLp f)
  apply weakEquation_congr_on (hloc v hv) Subset.rfl
  · have hvg : v.val =ᵐ[volume.restrict (Icc c d)] periodicRepresentative J a b u.val := by
      dsimp only [v]
      rw [periodicCellIsometry_gradient_pullback]
      exact periodicCellPullback_ae J a b c d hL hlen ha hb u.val
    have hvg' := (ae_restrict_iff' measurableSet_Icc).mp hvg
    filter_upwards [hvg',coefficientCellFlux_ae c d Ω (coordinatePeriodSet J (b-a)) A hAc hN hAN v]
      with x hx hflux
    intro hxo
    have hxc := cellInterior_subset_Icc c d hxo.2
    rw [hflux]
    simp only [cellZeroExtension,indicator_of_mem hxc,hx hxc]
  · have hfc := (ae_restrict_iff' measurableSet_Icc).mp hf.coeFn_toLp
    filter_upwards [hfc] with x hx
    intro hxo
    have hxc := cellInterior_subset_Icc c d hxo.2
    simp only [cellZeroExtension,indicator_of_mem hxc]
    exact (hx hxc).symm

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_GlobalWeakSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

theorem periodicRepresentative_equation_global
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M : ℝ} (hM : 0≤M)
    (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (periodicRepresentative J a b u.val x))
      (periodicRepresentative J a b f) := by
  have hload : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, periodicRepresentative J a b f x*φ.val x := by
    intro φ
    rw [hu φ]
    apply integral_congr_ae
    filter_upwards [coordinateWrap_ae_eq_self J a b hL] with x hx
    simp only [periodicRepresentative,Function.comp_apply,hx,id_eq]
  apply weakEquation_of_local
    ((locallyIntegrableOn_periodicFlux J a b hab hL A hA hAM u.val).mono_set htrans)
    ((locallyIntegrableOn_periodicRepresentative J a b hab hL f).mono_set htrans)
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  refine ⟨Ω∩cellInterior c d,hopen.inter (isOpen_cellInterior c d),⟨hx,hxc⟩,inter_subset_left,?_⟩
  exact periodicRepresentative_equation_on_cell J a b c d hL hlen ha hb Ω hΩ A
    hA.restrict hA.restrict hM hM (ae_restrict_of_ae hAM) (ae_restrict_of_ae hAM) hAp
    (periodicRepresentative J a b f)
    (memLp_periodicRepresentative_cell J a b c d hL hlen ha hb f)
    (periodicRepresentative_periodic J a b hL f) u hload

/-- Actual global periodic weak Dirichlet solvability. The value and gradient
come from the completed smooth zero-boundary test space; the global PDE is
proved across all fundamental-cell seams. -/
theorem exists_global_periodic_weak_solution
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M lam : ℝ} (hM : 0≤M)
    (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M) (hlam : 0<lam)
    (hell : ∀ᵐ x ∂volume, ∀ v : CellVectors m, lam*‖v‖^2 ≤ inner ℝ v (A x v))
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)),
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (periodicRepresentative J a b u.val x))
        (periodicRepresentative J a b f) ∧
      lam*‖u‖≤(2*(b k-a k))*‖f‖ := by
  obtain ⟨u,hu,hbound⟩ := exists_periodic_weak_solution a b hab Ω (coordinatePeriodSet J (b-a))
    k hface A hA.restrict hM (ae_restrict_of_ae hAM) hlam (ae_restrict_of_ae hell) f
  exact ⟨u,periodicRepresentative_equation_global J a b hab hL Ω hopen htrans hΩ A hA hM
    hAM hAp f u hu,hbound⟩

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodicH1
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

theorem periodicH1Pair_shifted_ae
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hcd : c≤d)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (hface' : ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    ∀ᵐ x ∂volume, x∈Icc c d →
      (periodicH1Pair c d Ω (coordinatePeriodSet J (b-a))
        (periodicCellIsometry J a b c d hL hlen ha hb Ω u)).1 x =
          periodicRepresentative J a b (periodicValue a b Ω _ u) x ∧
      (periodicH1Pair c d Ω (coordinatePeriodSet J (b-a))
        (periodicCellIsometry J a b c d hL hlen ha hb Ω u)).2 x =
          periodicRepresentative J a b u.val x := by
  have hv := periodicCellPullback_ae J a b c d hL hlen ha hb (periodicValue a b Ω _ u)
  have hg := periodicCellPullback_ae J a b c d hL hlen ha hb u.val
  rw [← periodicCellIsometry_value_pullback J a b c d hab hcd hL hlen ha hb Ω k hface hface' u] at hv
  rw [← periodicCellIsometry_gradient_pullback J a b c d hL hlen ha hb Ω u] at hg
  have hv' := (ae_restrict_iff' measurableSet_Icc).mp hv
  have hg' := (ae_restrict_iff' measurableSet_Icc).mp hg
  filter_upwards [hv', hg',
    periodicH1Pair_value_ae c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u),
    periodicH1Pair_gradient_ae c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u)]
      with x hx hy hz hw
  intro hxc
  simp only [hz, hw, cellZeroExtension, indicator_of_mem hxc]
  exact ⟨hx hxc, hy hxc⟩

/-- The explicit global periodic value and gradient are locally represented by
the genuine closure of smooth compactly supported H¹ graphs, including at
every seam of the original fundamental cell. -/
theorem periodicRepresentative_locally_H1
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (x : CellCoordinates m) (hx : x∈Ω) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m),
      IsOpen U ∧ x∈U ∧ U⊆Ω ∧ q∈OAI.Analysis.PDE.Weak.H1Zero univ ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y := by
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  have hface' := face_condition_shifted_cell J a b c d hab hL ha hb Ω hΩ k hk hface
  obtain ⟨η,U,hU,hxU,hsub,hη,hc,hs,hbounds,hone⟩ :=
    OAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau (hopen.inter (isOpen_cellInterior c d)) ⟨hx,hxc⟩
  have hM : ∀ y, |η y|≤1 := fun y ↦ by rw [abs_of_nonneg (hbounds y).1]; exact (hbounds y).2
  have hgcont := continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  obtain ⟨K,hK⟩ := ((OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc).isCompact_range hgcont).isBounded.exists_norm_le
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  let p := periodicH1Pair c d Ω (coordinatePeriodSet J (b-a)) v
  let q := OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM (fun y ↦ hK _ ⟨y,rfl⟩) p
  refine ⟨U,q,hU,hxU,hsub.trans inter_subset_left,?_,?_⟩
  · exact cutoff_periodicH1Pair_mem_H1Zero c d hcd Ω _ k hface' η hη hc
      (fun y hy ↦ cellInterior_subset_Icc c d (hs hy).2) hM (fun y ↦ hK _ ⟨y,rfl⟩)
      (subset_univ _) v
  · filter_upwards [cutoffH1Pair_eq_on U hU η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM
      (fun y ↦ hK _ ⟨y,rfl⟩) hone p,
      periodicH1Pair_shifted_ae J a b c d hab hcd hL hlen ha hb Ω k hface hface' u]
        with y hy hz
    intro hyU
    exact ⟨(hy hyU).1.trans (hz (cellInterior_subset_Icc c d (hsub hyU).2)).1,
      (hy hyU).2.trans (hz (cellInterior_subset_Icc c d (hsub hyU).2)).2⟩

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodicH1Equation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

theorem periodicCellL2Extension_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    ∀ᵐ x ∂volume, x∈Icc c d →
      cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f) x =
        periodicRepresentative J a b f x := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp
    (periodicCellPullback_ae J a b c d hL hlen ha hb f)
  filter_upwards [h, cellZeroExtensionL2_ae c d
    (periodicCellPullback J a b c d hL hlen ha hb f)] with x hx hy
  intro hxc
  simpa only [hy, cellZeroExtension, indicator_of_mem hxc] using hx hxc

/-- Every periodic variational weak solution has, near each point, an actual
global H¹ graph representative solving the same equation with a global L² load.
The representatives are identified with the periodic value and gradient. -/
theorem periodicRepresentative_local_H1_equation
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω
      (fun y ↦ A y (periodicRepresentative J a b u.val y))
      (periodicRepresentative J a b f))
    (x : CellCoordinates m) (hx : x∈Ω) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m)
      (F : Lp ℝ 2 (volume : Measure (CellCoordinates m))),
      IsOpen U ∧ x∈U ∧ U⊆Ω ∧ q∈OAI.Analysis.PDE.Weak.H1Zero univ ∧
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation U (fun y ↦ A y (q.2 y)) F ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y ∧
        F y=periodicRepresentative J a b f y := by
  obtain ⟨V,q,hV,hxV,hVΩ,hq,hqe⟩ := periodicRepresentative_locally_H1
    J a b hab hL Ω hopen htrans hΩ k hk hface u x hx
  obtain ⟨c,d,_,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  let F := cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f)
  have hFe : ∀ᵐ y ∂volume, y∈Icc c d → F y=periodicRepresentative J a b f y :=
    periodicCellL2Extension_ae J a b c d hL hlen ha hb f
  refine ⟨V∩cellInterior c d,q,F,hV.inter (isOpen_cellInterior c d),⟨hxV,hxc⟩,
    inter_subset_left.trans hVΩ,hq,?_,?_⟩
  · apply weakEquation_congr_on hweak (inter_subset_left.trans hVΩ)
    · filter_upwards [hqe] with y hy
      intro hyU
      rw [(hy hyU.1).2]
    · filter_upwards [hFe] with y hy
      intro hyU
      exact hy (cellInterior_subset_Icc c d hyU.2)
  · filter_upwards [hqe,hFe] with y hy hz
    intro hyU
    exact ⟨(hy hyU.1).1,(hy hyU.1).2,hz (cellInterior_subset_Icc c d hyU.2)⟩

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_L2Dominated
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational

theorem tendsto_toL2_of_dominated
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} (f : ℕ→X→H) (g : X→H)
    (hf : ∀n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (B : X→ℝ) (hB : MemLp B 2 μ)
    (hbound : ∀n, ∀x, ‖f n x‖≤B x) (hboundg : ∀x, ‖g x‖≤B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hi : Integrable (fun x ↦ (2*B x)^2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm (hB.const_mul 2).aestronglyMeasurable).mp (hB.const_mul 2)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hnorm : ∀n, ‖(hf n).toLp (f n)-hg.toLp g‖^2 = ∫x, ‖f n x-g x‖^2 ∂μ := by
    intro n
    rw [← MemLp.toLp_sub, norm_sq_toLp_eq_integral]
    rfl
  have ht : Tendsto (fun n ↦ ∫x, ‖f n x-g x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F:=fun n x ↦ ‖f n x-g x‖^2) (f:=fun _ ↦ (0:ℝ)) (fun x ↦ (2*B x)^2)
      (fun n ↦ by
        have hm : AEStronglyMeasurable (fun x ↦ ‖f n x-g x‖) μ :=
          ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm
        have hh : AEStronglyMeasurable (fun x ↦ ‖f n x-g x‖*‖f n x-g x‖) μ := hm.mul hm
        simpa only [pow_two] using hh) hi
      (fun n ↦ Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hB0 : 0≤B x := (norm_nonneg _).trans (hboundg x)
        have hb : ‖f n x-g x‖≤2*B x := (norm_sub_le _ _).trans (by linarith [hbound n x,hboundg x])
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2))
      (hlim.mono fun x hx ↦ by
        have ht : Tendsto (fun n ↦ f n x-g x) atTop (𝓝 (0:H)) := by
          simpa only [sub_self] using hx.sub (tendsto_const_nhds (x:=g x))
        simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
          ht.norm.pow 2)
    simpa only [integral_zero] using h
  have ht' : Tendsto (fun n ↦ ‖(hf n).toLp (f n)-hg.toLp g‖^2) atTop (𝓝 0) := by
    simpa only [hnorm] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto 0).comp ht'
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_LevelDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

theorem countable_regular_zeros {f : ℝ→ℝ} (hf : Differentiable ℝ f) :
    {x | f x=0 ∧ deriv f x≠0}.Countable := by
  apply (countable_setOfPred_isolated_right_within (s:={x | f x=0})).mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [← Filter.eventually_false_iff_eq_bot]
  have hn := (hf x).hasDerivAt.eventually_ne (c:=f x) hx.2
  have hn' : ∀ᶠ y in 𝓝[{y | f y=0}∩Ioi x] x, f y≠f x :=
    hn.filter_mono (nhdsWithin_mono _ (fun y hy ↦ ne_of_gt hy.2))
  filter_upwards [hn', self_mem_nhdsWithin] with y hy hz
  exact hy (hz.1.trans hx.1.symm)

theorem deriv_zero_ae_on_level {f : ℝ→ℝ} (hf : Differentiable ℝ f) :
    ∀ᵐ x ∂volume, f x=0 → deriv f x=0 := by
  have hzero : volume {x | f x=0 ∧ deriv f x≠0}=0 :=
    (countable_regular_zeros hf).measure_zero volume
  have ha : ∀ᵐ x ∂volume, x∉{x | f x=0 ∧ deriv f x≠0} :=
    ae_iff.mpr (by simpa using hzero)
  filter_upwards [ha] with x hx hfx
  by_contra hd
  exact hx ⟨hfx,hd⟩

variable {m : ℕ}

theorem hasDerivAt_insertNth (j : Fin (m+1)) (y : Fin m→ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (j.insertNth s y : CellCoordinates m)) (Pi.single j 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i=j
  · subst i
    simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · obtain ⟨l,rfl⟩ := i.exists_succAbove_eq hi
    simpa using hasDerivAt_const t (y l)

theorem cellGradient_zero_ae_on_level {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, u x=0 → cellGradient u x=0 := by
  have hj (j : Fin (m+1)) : ∀ᵐ x ∂volume, u x=0 → cellGradient u x j=0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) j
    have hp : MeasurableSet {x : CellCoordinates m | u x=0 → cellGradient u x j=0} := by
      simp only [imp_iff_not_or]
      exact (isClosed_eq hu.continuous continuous_const).measurableSet.compl.union
        (isClosed_eq (OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)) continuous_const).measurableSet
    have hpe : MeasurableSet {z : ℝ×(Fin m→ℝ) | u (e.symm z)=0 → cellGradient u (e.symm z) j=0} :=
      hp.preimage e.symm.measurable
    have hs (y : Fin m→ℝ) : ∀ᵐ t ∂volume,
        u (e.symm (t,y))=0 → cellGradient u (e.symm (t,y)) j=0 := by
      have hd (t : ℝ) := (hu.differentiable one_ne_zero (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_insertNth j y t)
      have hdiff : Differentiable ℝ (fun t ↦ u (j.insertNth t y)) :=
        fun t ↦ (hd t).differentiableAt
      have h := deriv_zero_ae_on_level hdiff
      filter_upwards [h] with t ht
      change u (j.insertNth t y)=0 → fderiv ℝ u (j.insertNth t y) (Pi.single j 1)=0
      rw [← (hd t).deriv]
      exact ht
    have hprod : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ×(Fin m→ℝ))),
        u (e.symm z)=0 → cellGradient u (e.symm z) j=0 :=
      (Measure.ae_prod_iff_ae_ae hpe).mpr ((Measure.ae_ae_comm hpe).mpr (Eventually.of_forall hs))
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) j).quasiMeasurePreserving.ae hprod
    simpa only [e, MeasurableEquiv.symm_apply_apply] using h
  filter_upwards [ae_all_iff.mpr hj] with x hx hzero
  ext j
  exact hx j hzero

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ValueCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

theorem valueCutoff_zero (c : ℝ) : valueCutoff c 0=0 := by simp [valueCutoff]

theorem contDiff_valueCutoff (c : ℝ) : ContDiff ℝ ∞ (valueCutoff c) :=
  (contDiff_const.sub (zeroValueBump.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_id

theorem hasDerivAt_valueCutoff (c t : ℝ) :
    HasDerivAt (valueCutoff c) (valueCutoffSlope (c*t)) t := by
  have hb := ((zeroValueBump.contDiff : ContDiff ℝ 1 (zeroValueBump : ℝ→ℝ)).differentiable one_ne_zero (c*t)).hasDerivAt
  have h := ((hasDerivAt_const t (1:ℝ)).sub (hb.comp t ((hasDerivAt_id t).const_mul c))).mul
    (hasDerivAt_id t)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp [valueCutoff, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  · simp [valueCutoffSlope, Pi.sub_apply, Function.comp_apply]
    ring

theorem abs_valueCutoff_le (c t : ℝ) : |valueCutoff c t|≤|t| := by
  rw [valueCutoff,abs_mul,abs_of_nonneg (sub_nonneg.mpr zeroValueBump.le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [zeroValueBump.nonneg (x:=c*t)])

theorem valueCutoff_eq_zero_of_small (c t : ℝ) (h : |c*t|≤1) : valueCutoff c t=0 := by
  have hb : zeroValueBump (c*t)=1 := zeroValueBump.one_of_mem_closedBall (by
    simpa [zeroValueBump,mem_closedBall,Real.dist_eq] using h)
  simp [valueCutoff,hb]

theorem zeroValueBump_deriv_zero {s : ℝ} (hs : 2 < |s|) : deriv zeroValueBump s=0 := by
  apply deriv_of_notMem_tsupport
  rw [zeroValueBump.tsupport_eq]
  simpa [zeroValueBump,mem_closedBall,Real.dist_eq] using not_le.mpr hs

theorem valueCutoff_eq_self_of_large (c t : ℝ) (h : 2≤|c*t|) : valueCutoff c t=t := by
  have hb : zeroValueBump (c*t)=0 := zeroValueBump.zero_of_le_dist (by
    simpa [zeroValueBump,Real.dist_eq] using h)
  simp [valueCutoff,hb]

theorem valueCutoffSlope_eq_one_of_large {s : ℝ} (hs : 2 < |s|) : valueCutoffSlope s=1 := by
  have hb : zeroValueBump s=0 := zeroValueBump.zero_of_le_dist (by
    simpa [zeroValueBump,Real.dist_eq] using hs.le)
  simp [valueCutoffSlope,hb,zeroValueBump_deriv_zero hs]

theorem valueCutoffSlope_bounded : ∃C:ℝ, 0≤C ∧ ∀s, |valueCutoffSlope s|≤C := by
  have hc : Continuous (deriv zeroValueBump) :=
    (zeroValueBump.contDiff : ContDiff ℝ 1 (zeroValueBump : ℝ→ℝ)).continuous_deriv le_rfl
  obtain ⟨D,hD⟩ := (zeroValueBump.hasCompactSupport.deriv.isCompact_range hc).isBounded.exists_norm_le
  have hD0 : 0≤D := (norm_nonneg _).trans (hD _ (mem_range_self 0))
  refine ⟨2+2*D,by positivity,fun s ↦ ?_⟩
  by_cases hs : 2 < |s|
  · rw [valueCutoffSlope_eq_one_of_large hs,abs_one]
    linarith
  · have hs' : |s|≤2 := le_of_not_gt hs
    have hb : |1-zeroValueBump s|≤1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr zeroValueBump.le_one)]
      linarith [zeroValueBump.nonneg (x:=s)]
    have hd : |deriv zeroValueBump s|≤D := hD _ (mem_range_self s)
    calc
      _ ≤ |1-zeroValueBump s|+|s*deriv zeroValueBump s| := by
        simpa only [valueCutoffSlope,sub_zero,zero_sub,abs_neg] using
          (abs_sub_le (1-zeroValueBump s) 0 (s*deriv zeroValueBump s))
      _ ≤ 1+2*D := by rw [abs_mul]; gcongr
      _ ≤ 2+2*D := by linarith

theorem eventually_large_nat_mul {t : ℝ} (ht : t≠0) :
    ∀ᶠ n:ℕ in atTop, 2 < |((n:ℝ)+1)*t| := by
  have hp : 0 < |t| := abs_pos.mpr ht
  obtain ⟨N,hN⟩ := exists_nat_gt (2/|t|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN' : 2<(N:ℝ)*|t| := (div_lt_iff₀ hp).mp hN
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  nlinarith

end OAI.Analysis.PDE.Variational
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

theorem contDiff_truncateValue {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    ContDiff ℝ ∞ (truncateValue u c) := (contDiff_valueCutoff c).comp hu

theorem tsupport_truncateValue_subset (u : CellCoordinates m→ℝ) (c : ℝ) :
    tsupport (truncateValue u c)⊆tsupport u := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp only [truncateValue,hzero,valueCutoff_zero])

theorem hasCompactSupport_truncateValue {u : CellCoordinates m→ℝ}
    (hc : HasCompactSupport u) (c : ℝ) : HasCompactSupport (truncateValue u c) :=
  hc.of_isClosed_subset isClosed_closure (tsupport_truncateValue_subset u c)

theorem tsupport_truncateValue_inside {u : CellCoordinates m→ℝ} (hu : Continuous u)
    {Ω : Set (CellCoordinates m)} (hz : ∀x∉Ω,u x=0) (c : ℝ) :
    tsupport (truncateValue u c)⊆Ω := by
  have hsub : tsupport (truncateValue u c)⊆{x | 1≤|c*u x|} := by
    apply closure_minimal _ (isClosed_le continuous_const ((continuous_const.mul hu).abs))
    intro x hx
    exact (lt_of_not_ge (fun h ↦ hx (valueCutoff_eq_zero_of_small c (u x) h))).le
  intro x hx
  by_contra hxo
  have h := hsub hx
  change 1≤|c*u x| at h
  simp only [hz x hxo,mul_zero,abs_zero] at h
  linarith

theorem cellGradient_truncateValue {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ 1 u)
    (c : ℝ) (x : CellCoordinates m) :
    cellGradient (truncateValue u c) x=valueCutoffSlope (c*u x) • cellGradient u x := by
  have h := (hasDerivAt_valueCutoff c (u x)).comp_hasFDerivAt x
    (hu.differentiable one_ne_zero x).hasFDerivAt
  change HasFDerivAt (truncateValue u c) (valueCutoffSlope (c*u x) • fderiv ℝ u x) x at h
  ext j
  change fderiv ℝ (truncateValue u c) x (Pi.single j 1)=_
  rw [h.fderiv]
  simp [cellGradient_apply]

theorem truncateValue_tendsto (u : CellCoordinates m→ℝ) (x : CellCoordinates m) :
    Tendsto (fun n:ℕ ↦ truncateValue u ((n:ℝ)+1) x) atTop (𝓝 (u x)) := by
  by_cases hx : u x=0
  · simpa only [truncateValue,hx,valueCutoff_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_large_nat_mul hx] with n hn
    exact (valueCutoff_eq_self_of_large _ _ hn.le).symm

theorem cellGradient_truncateValue_tendsto {u : CellCoordinates m→ℝ}
    (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, Tendsto (fun n:ℕ ↦ cellGradient (truncateValue u ((n:ℝ)+1)) x)
      atTop (𝓝 (cellGradient u x)) := by
  filter_upwards [cellGradient_zero_ae_on_level hu] with x hx
  by_cases hzero : u x=0
  · simpa only [cellGradient_truncateValue hu,hx hzero,smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:CellVectors m)) atTop (𝓝 0))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_large_nat_mul hzero] with n hn
    rw [cellGradient_truncateValue hu,valueCutoffSlope_eq_one_of_large hn,one_smul]

/-- Smooth compact zero extensions are in the actual H¹ closure of smooth
functions compactly supported strictly inside the open domain. -/
theorem smooth_zero_extension_mem_H1Zero
    (u : CellCoordinates m→ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {Ω : Set (CellCoordinates m)} (hz : ∀x∉Ω,u x=0) :
    OAI.Analysis.PDE.Weak.smoothH1Pair u hu hc∈OAI.Analysis.PDE.Weak.H1Zero Ω := by
  let v (n:ℕ) := truncateValue u ((n:ℝ)+1)
  have hv (n:ℕ) : ContDiff ℝ ∞ (v n) := contDiff_truncateValue hu _
  have hvc (n:ℕ) : HasCompactSupport (v n) := hasCompactSupport_truncateValue hc _
  have hm (n:ℕ) : OAI.Analysis.PDE.Weak.smoothH1Pair (v n) (hv n) (hvc n)∈OAI.Analysis.PDE.Weak.H1Zero Ω :=
    OAI.Analysis.PDE.Weak.smoothH1Pair_mem_H1Zero _ _ _ (tsupport_truncateValue_inside hu.continuous hz _)
  suffices hconv : Tendsto (fun n ↦ OAI.Analysis.PDE.Weak.smoothH1Pair (v n) (hv n) (hvc n)) atTop
      (𝓝 (OAI.Analysis.PDE.Weak.smoothH1Pair u hu hc)) from
    isClosed_closure.mem_of_tendsto hconv (Eventually.of_forall hm)
  apply Tendsto.prodMk_nhds
  · apply tendsto_toL2_of_dominated (fun n ↦ v n) u
      (fun n ↦ (hv n).continuous.memLp_of_hasCompactSupport (hvc n))
      (hu.continuous.memLp_of_hasCompactSupport hc) (fun x ↦ |u x|)
      (hu.continuous.memLp_of_hasCompactSupport hc).norm
    · exact fun n x ↦ abs_valueCutoff_le _ _
    · exact fun x ↦ le_rfl
    · exact Eventually.of_forall (truncateValue_tendsto u)
  · obtain ⟨C,hC,hbound⟩ := valueCutoffSlope_bounded
    let B := max C 1
    have hB : 0≤B := le_trans hC (le_max_left _ _)
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    have hgu : MemLp (cellGradient u) 2 volume :=
      (continuous_cellGradient hu1).memLp_of_hasCompactSupport (OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc)
    apply tendsto_toL2_of_dominated (fun n ↦ cellGradient (v n)) (cellGradient u)
      (fun n ↦ (continuous_cellGradient ((hv n).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
        (OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient (hvc n))) hgu
      (fun x ↦ B*‖cellGradient u x‖) (hgu.norm.const_mul B)
    · intro n x
      rw [cellGradient_truncateValue hu1,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hbound _).trans (le_max_left _ _)) (norm_nonneg _)
    · intro x
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
    · exact cellGradient_truncateValue_tendsto hu1

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_BoundaryH1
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

/-- Compact localization preserves the genuine zero-Dirichlet graph closure,
even when the localization meets the boundary of the domain. -/
theorem cutoff_periodicH1Pair_mem_H1Zero_domain
    (a b : CellCoordinates m) (hab : a≤b) (Ω P : Set (CellCoordinates m))
    (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (η : CellCoordinates m→ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η⊆Icc a b)
    {M K : ℝ} (hM : ∀x,|η x|≤M) (hK : ∀x,‖cellGradient η x‖≤K)
    (u : PeriodicH10 a b Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (periodicH1Pair a b Ω P u)∈OAI.Analysis.PDE.Weak.H1Zero Ω := by
  have hclosed : IsClosed {v : PeriodicH10 a b Ω P |
      OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK (periodicH1Pair a b Ω P v)∈OAI.Analysis.PDE.Weak.H1Zero Ω} :=
    isClosed_closure.preimage ((OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM hK).continuous.comp
      (periodicH1Pair a b Ω P).continuous)
  apply closure_minimal (s:=range (periodicTestEmbedding a b Ω P)) ?_ hclosed
    (denseRange_periodicTestEmbedding a b Ω P u)
  rintro v ⟨t,rfl⟩
  change OAI.Analysis.PDE.Weak.cutoffH1Pair η _ hM hK (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P t))∈OAI.Analysis.PDE.Weak.H1Zero Ω
  rw [cutoff_periodicH1Pair_test a b hab Ω P k hface η hη hc hcell hM hK t]
  apply smooth_zero_extension_mem_H1Zero
  intro x hx
  rw [t.property.2.1 x hx,mul_zero]

/-- The actual periodic weak solution has a genuine zero-boundary H¹
representative near every point of the transverse slab, including lateral
boundary points and intersections with fundamental-cell seams. -/
theorem periodicRepresentative_boundary_H1_equation
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (A : CellCoordinates m→CellVectors m→L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω
      (fun y ↦ A y (periodicRepresentative J a b u.val y)) (periodicRepresentative J a b f))
    (x : CellCoordinates m) (hx : x∈transverseInterior J a b) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m)
      (F : Lp ℝ 2 (volume : Measure (CellCoordinates m))),
      IsOpen U ∧ x∈U ∧ q∈OAI.Analysis.PDE.Weak.H1Zero Ω ∧
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩U) (fun y ↦ A y (q.2 y)) F ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y ∧
        F y=periodicRepresentative J a b f y := by
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  have hface' := face_condition_shifted_cell J a b c d hab hL ha hb Ω hΩ k hk hface
  obtain ⟨η,U,hU,hxU,hsub,hη,hc,hs,hbounds,hone⟩ :=
    OAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau (isOpen_cellInterior c d) hxc
  have hM : ∀ y, |η y|≤1 := fun y ↦ by rw [abs_of_nonneg (hbounds y).1]; exact (hbounds y).2
  obtain ⟨K,hK⟩ := ((OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc).isCompact_range
    (continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))).isBounded.exists_norm_le
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  let p := periodicH1Pair c d Ω (coordinatePeriodSet J (b-a)) v
  let q := OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM (fun y ↦ hK _ ⟨y,rfl⟩) p
  let F := cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f)
  have hq : q∈OAI.Analysis.PDE.Weak.H1Zero Ω := cutoff_periodicH1Pair_mem_H1Zero_domain c d hcd Ω _ k hface' η hη hc
    (hs.trans (cellInterior_subset_Icc c d)) hM (fun y ↦ hK _ ⟨y,rfl⟩) v
  have hqe : ∀ᵐ y ∂volume, y∈U →
      q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
      q.2 y=periodicRepresentative J a b u.val y := by
    filter_upwards [cutoffH1Pair_eq_on U hU η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hM
      (fun y ↦ hK _ ⟨y,rfl⟩) hone p,
      periodicH1Pair_shifted_ae J a b c d hab hcd hL hlen ha hb Ω k hface hface' u] with y hy hz
    intro hyU
    exact ⟨(hy hyU).1.trans (hz (cellInterior_subset_Icc c d (hsub hyU))).1,
      (hy hyU).2.trans (hz (cellInterior_subset_Icc c d (hsub hyU))).2⟩
  have hFe : ∀ᵐ y ∂volume, y∈U → F y=periodicRepresentative J a b f y := by
    filter_upwards [periodicCellL2Extension_ae J a b c d hL hlen ha hb f] with y hy
    exact fun hyU ↦ hy (cellInterior_subset_Icc c d (hsub hyU))
  refine ⟨U,q,F,hU,hxU,hq,?_,?_⟩
  · apply weakEquation_congr_on hweak inter_subset_left
    · filter_upwards [hqe] with y hy
      exact fun hyU ↦ congrArg (A y) (hy hyU.2).2
    · filter_upwards [hFe] with y hy
      exact fun hyU ↦ hy hyU.2
  · filter_upwards [hqe,hFe] with y hy hz
    exact fun hyU ↦ ⟨(hy hyU).1,(hy hyU).2,hz hyU⟩

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_ChartTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual compact smooth tests transported through a local boundary
chart. A cutoff prevents the global formula for the inverse chart from
creating unwanted tests outside the physical coordinate patch. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

theorem exists_compact_chart_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hinv : ∀ x ∈ U, P (G x) = x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧
      (∀ x ∈ U, ψ (G x) = φ x) ∧
      (∀ x ∈ U, (fderiv ℝ ψ (G x)).comp (fderiv ℝ G x) = fderiv ℝ φ x) := by
  have hKV : G '' tsupport φ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hGU (hφU hx)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
      (hs.image hG.continuous) hV hKV (k := ⊤)
  let ψ := fun x => χ x * φ (P x)
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul (hφ.comp hP)
  have hψV : tsupport ψ ⊆ V := by
    intro x hx
    by_contra hxV
    have he : ψ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hχzero x hxV] with y hy
      simp [ψ, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
  have hψs : HasCompactSupport ψ :=
    isCompact_of_isClosed_isBounded isClosed_closure (hVb.subset hψV)
  have hψG (x) (hx : x ∈ U) : ψ (G x) = φ x := by
    by_cases hz : φ x = 0
    · simp [ψ, hinv x hx, hz]
    · have hxS : x ∈ tsupport φ := subset_tsupport φ hz
      have hc := (hχone (G x) ⟨x, hxS, rfl⟩).eq_of_nhds
      simp [ψ, hc, hinv x hx]
  refine ⟨ψ, hψ, hψs, hψV, hψG, ?_⟩
  intro x hx
  have he : (fun y => ψ (G y)) =ᶠ[𝓝 x] φ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hψG y hy
  have hc := ((hψ.differentiable (by simp) (G x)).hasFDerivAt.comp x
    (hG.differentiable (by simp) x).hasFDerivAt).fderiv
  exact hc.symm.trans he.fderiv_eq

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Pullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The divergence-form weak equation under a genuine local smooth
coordinate change, including the Jacobian weight. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem WeakFluxEquation.pullback (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {H : E → E} {f : E → ℝ} (hweak : WeakFluxEquation μ V H f) :
    WeakFluxEquation μ U
      (fun y => |(fderiv ℝ G y).det| • (fderiv ℝ P (G y) (H (G y))))
      (fun y => |(fderiv ℝ G y).det| * f (G y)) := by
  have himage : G '' U = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hGU hy
    · intro hx
      exact ⟨P x, hPV hx, hGP x hx⟩
  have hinj : InjOn G U := by
    intro x hx y hy hxy
    have hh := congrArg P hxy
    simpa only [hPG x hx, hPG y hy] using hh
  have hchange (k : E → ℝ) : (∫ x in V, k x ∂μ) =
      ∫ y in U, |(fderiv ℝ G y).det| * k (G y) ∂μ := by
    rw [← himage]
    simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ
      hU.measurableSet (fun y _ => (hG.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      hinj k
  intro φ hφ hs hφU
  obtain ⟨ψ, hψ, hψs, hψV, hψG, hdψG⟩ :=
    exists_compact_chart_test hU hV hVb hG hP hGU hPG φ hφ hs hφU
  have hJQ (y) (hy : y ∈ U) :
      (fderiv ℝ G y).comp (fderiv ℝ P (G y)) = ContinuousLinearMap.id ℝ E := by
    have he : (fun x => G (P x)) =ᶠ[𝓝 (G y)] id := by
      filter_upwards [hV.mem_nhds (hGU hy)] with x hx
      exact hGP x hx
    have hc := ((hG.differentiable (by simp) (P (G y))).hasFDerivAt.comp (G y)
      (hP.differentiable (by simp) (G y)).hasFDerivAt).fderiv
    rw [hPG y hy] at hc
    have hh := hc.symm.trans he.fderiv_eq
    simpa using hh
  have hpull (y) (hy : y ∈ U) :
      fderiv ℝ φ y (fderiv ℝ P (G y) (H (G y))) = fderiv ℝ ψ (G y) (H (G y)) := by
    have hd := congrArg (fun T => T (fderiv ℝ P (G y) (H (G y)))) (hdψG y hy)
    have hi := congrArg (fun T => T (H (G y))) (hJQ y hy)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hd hi
    rw [hi] at hd
    exact hd.symm
  have hψleft : (∫ x in V, fderiv ℝ ψ x (H x) ∂μ) =
      ∫ x, fderiv ℝ ψ x (H x) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hψV ht))]
    rfl
  have hψright : (∫ x in V, f x * ψ x ∂μ) = ∫ x, f x * ψ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hψV ht))]
    ring
  have hφleft : (∫ y in U, fderiv ℝ φ y
      (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ) =
      ∫ y, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hy (hφU ht))]
    rfl
  have hφright : (∫ y in U, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ) =
      ∫ y, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hφU ht))]
    ring
  rw [← hφleft, ← hφright]
  calc
    (∫ y in U, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ) =
        ∫ y in U, |(fderiv ℝ G y).det| * fderiv ℝ ψ (G y) (H (G y)) ∂μ := by
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      dsimp only
      rw [map_smul, smul_eq_mul, hpull y hy]
    _ = ∫ x in V, fderiv ℝ ψ x (H x) ∂μ :=
      (hchange (fun x => fderiv ℝ ψ x (H x))).symm
    _ = ∫ x in V, f x * ψ x ∂μ := by rw [hψleft, hψright]; exact hweak ψ hψ hψs hψV
    _ = ∫ y in U, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ := by
      rw [hchange]
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      dsimp only
      rw [hψG y hy]
      ring

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_Measure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The bounded distortion estimate required to pull L² and Sobolev
functions through a boundary-flattening chart. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem chart_map_measure_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (_ : MeasurableSet U) (hV : MeasurableSet V)
    {G P : E → E} (hG : Measurable G) (hP : DifferentiableOn ℝ P V)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {C : ℝ} (hC : ∀ x ∈ V, |(fderivWithin ℝ P V x).det| ≤ C) :
    Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ := by
  apply Measure.le_iff.mpr
  intro s hs
  have hinj : InjOn P V := by
    intro x hx y hy he
    have hh := congrArg G he
    simpa only [hGP x hx, hGP y hy] using hh
  have himage : P '' (s ∩ V) = G ⁻¹' s ∩ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa only [mem_preimage, hGP y hy.2] using hy.1, hPV hy.2⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨G x, ⟨hx, hGU hxU⟩, hPG x hxU⟩
  have hderiv : ∀ x ∈ s ∩ V, HasFDerivWithinAt P (fderivWithin ℝ P V x) (s ∩ V) x := by
    intro x hx
    exact (hP x hx.2).hasFDerivWithinAt.mono inter_subset_right
  rw [Measure.map_apply hG hs, Measure.restrict_apply (hs.preimage hG),
    ← himage, ← lintegral_abs_det_fderiv_eq_addHaar_image μ (hs.inter hV) hderiv
      (hinj.mono inter_subset_right), Measure.smul_apply, smul_eq_mul]
  calc
    (∫⁻ x in s ∩ V, ENNReal.ofReal |(fderivWithin ℝ P V x).det| ∂μ) ≤
        ∫⁻ _x in s ∩ V, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hs.inter hV)] with x hx
      exact ENNReal.ofReal_le_ofReal (hC x hx.2)
    _ = ENNReal.ofReal C * μ (s ∩ V) := by simp
    _ ≤ ENNReal.ofReal C * μ s := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)

theorem chart_map_measure_le_of_fderiv (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {G P : E → E} (hG : Continuous G) (hP : Differentiable ℝ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {C : ℝ} (hC : ∀ x ∈ V, |(fderiv ℝ P x).det| ≤ C) :
    Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ := by
  apply chart_map_measure_le μ hU.measurableSet hV.measurableSet hG.measurable
    hP.differentiableOn hGU hPV hPG hGP
  intro x hx
  rw [fderivWithin_of_isOpen hV hx]
  exact hC x hx

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_AE
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem chart_quasiMeasurePreserving (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : Continuous G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z) :
    Measure.QuasiMeasurePreserving G (μ.restrict U) μ := by
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP.continuous_fderiv (by norm_num))
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨hG.measurable, Measure.absolutelyContinuous_of_le_smul
    (chart_map_measure_le_of_fderiv μ hU hV hG (hP.differentiable one_ne_zero) (C := C)
      hGU hPV hPG hGP ?_)⟩
  intro y hy
  simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_JacobianSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the ordinary real-volume Jacobian on the nonsingular
physical parameter domain. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_continuousLinearMap_det (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    ContDiff ℝ k (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have he (L : E →L[ℝ] E) : L.det = (T L).det := by
    exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  simp_rw [he, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (contDiff_apply_apply ℝ ℝ (σ i) i).comp T.contDiff

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Weak_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of coordinate-gradient weak equations with the
coordinate-free flux equation used for boundary changes of variables. -/

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem fderiv_eq_cellGradient_pairing (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    fderiv ℝ u x (WithLp.ofLp v) = inner ℝ v (OAI.Analysis.PDE.Variational.cellGradient u x) := by
  have hv : WithLp.ofLp v = ∑ i : Fin (m + 1), v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp [PiLp.inner_apply, OAI.Analysis.PDE.Variational.cellGradient, RCLike.inner_apply, mul_comm]

theorem weakDivergenceEquation_iff_weakFluxEquation
    (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    WeakDivergenceEquation Ω H f ↔
      WeakFluxEquation volume Ω (fun x => WithLp.ofLp (H x)) f := by
  unfold WeakDivergenceEquation WeakFluxEquation
  simp only [fderiv_eq_cellGradient_pairing]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_GradientPullback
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

theorem chartGradientMap_apply (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (m + 1)) :
    chartGradientMap G x v i = inner ℝ v (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))) := by
  simp [chartGradientMap, real_inner_comm]

theorem cellGradient_comp_chart {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : DifferentiableAt ℝ G x) (hu : DifferentiableAt ℝ u (G x)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ G) x = chartGradientMap G x (OAI.Analysis.PDE.Variational.cellGradient u (G x)) := by
  ext i
  rw [chartGradientMap_apply]
  change fderiv ℝ (u ∘ G) x (Pi.single i 1) = _
  rw [(hu.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  exact fderiv_eq_cellGradient_pairing u (G x)
    (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))) |>.trans (real_inner_comm _ _)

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

theorem coordinateTangentMap_apply (T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) : coordinateTangentMap T v = WithLp.toLp 2 (T (WithLp.ofLp v)) := rfl

theorem coordinateTangentMap_comp (T S : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m) :
    coordinateTangentMap (T.comp S) = (coordinateTangentMap T).comp (coordinateTangentMap S) := by
  ext v i
  rfl

theorem coordinateTangentMap_id :
    coordinateTangentMap (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellCoordinates m)) =
      ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m) := by
  ext v i
  rfl

theorem chartGradientMap_eq_adjoint (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    chartGradientMap G x = (coordinateTangentMap (fderiv ℝ G x)).adjoint := by
  ext v i
  rw [chartGradientMap_apply]
  have h := (coordinateTangentMap (fderiv ℝ G x)).adjoint_inner_left (EuclideanSpace.single i 1) v
  simpa [coordinateTangentMap_apply, EuclideanSpace.inner_single_right] using h.symm

theorem chartGradientMap_inverse
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen U) (hV : IsOpen V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (chartGradientMap P (G y)).comp (chartGradientMap G y) = ContinuousLinearMap.id ℝ _ := by
  have he : (fun z => G (P z)) =ᶠ[𝓝 (G y)] id := by
    filter_upwards [hV.mem_nhds (hGU hy)] with z hz
    exact hGP z hz
  have hd := ((hG.differentiable one_ne_zero (P (G y))).hasFDerivAt.comp (G y)
    (hP.differentiable one_ne_zero (G y)).hasFDerivAt).fderiv
  rw [hPG y hy] at hd
  have hJ : (fderiv ℝ G y).comp (fderiv ℝ P (G y)) = ContinuousLinearMap.id ℝ _ := by
    simpa using hd.symm.trans he.fderiv_eq
  rw [chartGradientMap_eq_adjoint, chartGradientMap_eq_adjoint, ← ContinuousLinearMap.adjoint_comp,
    ← coordinateTangentMap_comp, hJ, coordinateTangentMap_id]
  exact ContinuousLinearMap.adjoint_id

theorem chart_fderiv_inverse
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (fderiv ℝ P (G y)).comp (fderiv ℝ G y) = ContinuousLinearMap.id ℝ _ := by
  have he : (fun z => P (G z)) =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hPG z hz
  have hd := ((hP.differentiable one_ne_zero (G y)).hasFDerivAt.comp y
    (hG.differentiable one_ne_zero y).hasFDerivAt).fderiv
  simpa using hd.symm.trans he.fderiv_eq

theorem chartGradientMap_inverse_other
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (chartGradientMap G y).comp (chartGradientMap P (G y)) = ContinuousLinearMap.id ℝ _ := by
  rw [chartGradientMap_eq_adjoint, chartGradientMap_eq_adjoint, ← ContinuousLinearMap.adjoint_comp,
    ← coordinateTangentMap_comp, chart_fderiv_inverse hU hG hP hPG hy, coordinateTangentMap_id]
  exact ContinuousLinearMap.adjoint_id

theorem chartJacobian_ne_zero
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (fderiv ℝ G y).det ≠ 0 := by
  have hd := congrArg (fun T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m => T.det)
    (chart_fderiv_inverse hU hG hP hPG hy)
  change LinearMap.det ((fderiv ℝ P (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap) =
    LinearMap.det LinearMap.id at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd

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

theorem contDiff_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (chartGradientMap G) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hp : ContDiff ℝ ∞ (fun x => ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m+1) => ℝ)).contDiff.comp
      (by
        apply contDiff_pi.mpr
        intro i
        exact (innerSL ℝ : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ).contDiff.comp
          (by fun_prop))
  unfold chartGradientMap
  fun_prop

theorem chartCoefficient_form (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    inner ℝ (chartCoefficient A G P w y v) v =
      w y * inner ℝ (A (G y) (chartGradientMap P (G y) v))
        (chartGradientMap P (G y) v) := by
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem contDiff_chartCoefficient
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} {w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (chartCoefficient A G P w) := by
  have hC := (contDiff_chartGradientMap hP).comp hG
  have hCA : ContDiff ℝ ∞ (fun y => (chartGradientMap P (G y)).adjoint) :=
    (ContinuousLinearMap.adjoint : (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) ≃ₗᵢ[ℝ]
      (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)).contDiff.comp hC
  unfold chartCoefficient
  fun_prop

theorem contDiff_chartJacobian {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (fun y => (fderiv ℝ G y).det) :=
  (OAI.Analysis.PDE.Green.contDiff_continuousLinearMap_det (OAI.Analysis.PDE.Variational.CellCoordinates m) ∞).comp
    (hG.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_L2Pullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded pullback on actual L² equivalence classes, with zero extension
from a measurable chart domain. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.PDE.Weak

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem boundedComposeL2_ae (μ : Measure X) (ν : Measure Y) (G : X → Y)
    (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G μ ≤ c • ν) (u : Lp F 2 ν) :
    boundedComposeL2 μ ν G hG hc hbound u =ᵐ[μ] fun x => u (G x) := by
  have hm : MeasurePreserving G μ (Measure.map G μ) := ⟨hG, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc hbound u))

theorem zeroExtendL2_ae (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : zeroExtendL2 μ U hU u =ᵐ[μ] U.indicator u :=
  zeroExtendL2Fun_ae μ U hU u

theorem chartComposeL2_ae (μ : Measure X) (ν : Measure Y) (U : Set X) (hU : MeasurableSet U)
    (G : X → Y) (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G (μ.restrict U) ≤ c • ν) (u : Lp F 2 ν) :
    chartComposeL2 μ ν U hU G hG hc hbound u =ᵐ[μ] U.indicator (fun x => u (G x)) := by
  have ha := (ae_restrict_iff' hU).mp (boundedComposeL2_ae (μ.restrict U) ν G hG hc hbound u)
  change zeroExtendL2 μ U hU (boundedComposeL2 (μ.restrict U) ν G hG hc hbound u) =ᵐ[μ] _
  filter_upwards [zeroExtendL2_ae μ U hU (boundedComposeL2 (μ.restrict U) ν G hG hc hbound u),
    ha] with x hx hy
  rw [hx]
  by_cases hh : x ∈ U
  · simpa [hh] using hy hh
  · simp [hh]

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

theorem chartGradientL2_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    (u : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    chartGradientL2 U hU G hG hc hmap hM u =ᵐ[volume]
      U.indicator (fun y => chartGradientMap G y (u (G y))) := by
  let w := boundedComposeL2 (volume.restrict U) volume G hG.continuous.measurable hc hmap u
  let hJ := (continuous_chartGradientMap hG).aestronglyMeasurable (μ := volume.restrict U)
  let hB : ∀ᵐ y ∂volume.restrict U, ‖chartGradientMap G y‖ ≤ M :=
    (ae_restrict_iff' hU).mpr (Eventually.of_forall hM)
  let v := fieldMultiplierCLM (chartGradientMap G) hJ hB w
  have hw := (ae_restrict_iff' hU).mp
    (boundedComposeL2_ae (volume.restrict U) volume G hG.continuous.measurable hc hmap u)
  have hv := (ae_restrict_iff' hU).mp (fieldMultiplierCLM_ae (chartGradientMap G) hJ hB w)
  change zeroExtendL2 volume U hU v =ᵐ[volume] _
  filter_upwards [zeroExtendL2_ae volume U hU v, hw, hv] with y hy hw hv
  rw [hy]
  by_cases hh : y ∈ U
  · simp only [indicator_of_mem hh]
    exact (hv hh).trans (congrArg (chartGradientMap G y) (hw hh))
  · simp only [indicator_of_notMem hh]

theorem chartH1Pair_value_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) (p : H1Pair m) :
    (chartH1Pair U hU G hG hc hmap hM p).1 =ᵐ[volume] U.indicator (fun y => p.1 (G y)) :=
  chartComposeL2_ae volume volume U hU G hG.continuous.measurable hc hmap p.1

theorem chartH1Pair_gradient_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) (p : H1Pair m) :
    (chartH1Pair U hU G hG hc hmap hM p).2 =ᵐ[volume]
      U.indicator (fun y => chartGradientMap G y (p.2 (G y))) :=
  chartGradientL2_ae U hU G hG hc hmap hM p.2

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_H1Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Zero-Dirichlet H¹ functions remain zero-Dirichlet H¹ functions under
a genuine smooth boundary chart. The chain rule is obtained from smooth
approximations in the actual L² graph, not postulated for weak derivatives. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem chartH1Pair_smooth
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ ∞ G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    (u ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ)
    (hsu : HasCompactSupport u) (hsψ : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (hψG : ∀ y ∈ U, ψ y = u (G y)) :
    chartH1Pair U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM (smoothH1Pair u hu hsu) =
      smoothH1Pair ψ hψ hsψ := by
  have hq : Measure.QuasiMeasurePreserving G (volume.restrict U) volume :=
    ⟨hG.continuous.measurable, Measure.absolutelyContinuous_of_le_smul hmap⟩
  have hvalue := (ae_restrict_iff' hU.measurableSet).mp
    (hq.ae (smoothH1Pair_value_ae u hu hsu))
  have hgradient := (ae_restrict_iff' hU.measurableSet).mp
    (hq.ae (smoothH1Pair_gradient_ae u hu hsu))
  have hchain (y) (hy : y ∈ U) :
      OAI.Analysis.PDE.Variational.cellGradient ψ y = chartGradientMap G y (OAI.Analysis.PDE.Variational.cellGradient u (G y)) := by
    have he : ψ =ᶠ[𝓝 y] u ∘ G := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hψG z hz
    have hh := cellGradient_comp_chart (hG.differentiable (by simp) y)
      (hu.differentiable (by simp) (G y))
    have heq : OAI.Analysis.PDE.Variational.cellGradient ψ y = OAI.Analysis.PDE.Variational.cellGradient (u ∘ G) y := by
      ext i
      exact congrArg (fun T => T (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ))
    exact heq.trans hh
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [chartH1Pair_value_ae U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM
        (smoothH1Pair u hu hsu), smoothH1Pair_value_ae ψ hψ hsψ, hvalue] with y hy hψy huy
    rw [hy, hψy]
    by_cases hh : y ∈ U
    · rw [indicator_of_mem hh, huy hh, hψG y hh]
    · rw [indicator_of_notMem hh, image_eq_zero_of_notMem_tsupport (fun ht => hh (hψU ht))]
  · apply Lp.ext
    filter_upwards [chartH1Pair_gradient_ae U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM
        (smoothH1Pair u hu hsu), smoothH1Pair_gradient_ae ψ hψ hsψ, hgradient] with y hy hψy huy
    rw [hy, hψy]
    by_cases hh : y ∈ U
    · rw [indicator_of_mem hh, huy hh, hchain y hh]
    · rw [indicator_of_notMem hh]
      ext i
      simp only [PiLp.zero_apply, OAI.Analysis.PDE.Variational.cellGradient_apply,
        fderiv_of_notMem_tsupport ℝ (fun ht => hh (hψU ht)), zero_apply]

theorem H1Zero.chart_pullback
    {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hΩ : Ω ⊆ V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    {p : H1Pair m} (hp : p ∈ H1Zero Ω) :
    chartH1Pair U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM p ∈
      H1Zero (U ∩ G ⁻¹' Ω) := by
  have hclosed : IsClosed {q : H1Pair m |
      chartH1Pair U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM q ∈
        H1Zero (U ∩ G ⁻¹' Ω)} :=
    isClosed_closure.preimage (chartH1Pair U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hclosed hp
  rintro q ⟨u, hu, hsu, huΩ, rfl⟩
  obtain ⟨ψ, hψ, hsψ, hψU, hψP, _⟩ :=
    exists_compact_chart_test hV hU hUb hP hG hPV hGP u hu hsu (huΩ.trans hΩ)
  have hψG : ∀ y ∈ U, ψ y = u (G y) := by
    intro y hy
    have hh := hψP (G y) (hGU hy)
    rwa [hPG y hy] at hh
  change chartH1Pair U hU.measurableSet G (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hc hmap hM (smoothH1Pair u hu hsu) ∈
    H1Zero (U ∩ G ⁻¹' Ω)
  rw [chartH1Pair_smooth hU G hG hc hmap hM u ψ hu hψ hsu hsψ hψU hψG]
  apply smoothH1Pair_mem_H1Zero
  have hsupport : tsupport ψ ⊆ G ⁻¹' tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport u).preimage hG.continuous)
    intro y hy
    have hyU : y ∈ U := hψU (subset_closure hy)
    apply subset_closure
    change u (G y) ≠ 0
    rwa [← hψG y hyU]
  intro y hy
  exact ⟨hψU hy, huΩ (hsupport hy)⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_H1BoundedChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded smooth coordinate neighborhoods give a genuine bounded H¹
pullback without any supplied Jacobian or gradient-transport estimates. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem exists_chartH1Pullback
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x) :
    ∃ T : H1Pair m →L[ℝ] H1Pair m,
      (∀ p, (T p).1 =ᵐ[volume] U.indicator (fun y => p.1 (G y))) ∧
      (∀ p, (T p).2 =ᵐ[volume]
        U.indicator (fun y => chartGradientMap G y (p.2 (G y)))) ∧
      (∀ Ω ⊆ V, ∀ p ∈ H1Zero Ω, T p ∈ H1Zero (U ∩ G ⁻¹' Ω)) := by
  have hUc : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP1.continuous_fderiv (by norm_num))
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn
    (continuous_chartGradientMap hG1).continuousOn
  have hmap : Measure.map G (volume.restrict U) ≤ ENNReal.ofReal C • volume := by
    apply chart_map_measure_le_of_fderiv volume hU hV hG.continuous
      (hP.differentiable (by simp)) hGU hPV hPG hGP
    intro y hy
    simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)
  have hb : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M :=
    fun y hy => hM y (subset_closure hy)
  refine ⟨chartH1Pair U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb,
    ?_, ?_, ?_⟩
  · exact chartH1Pair_value_ae U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb
  · exact chartH1Pair_gradient_ae U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb
  · intro Ω hΩ p hp
    exact OAI.Analysis.PDE.Weak.H1Zero.chart_pullback hU hV hUb hΩ hG hP hGU hPV hPG hGP
      ENNReal.ofReal_ne_top hmap hb hp

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_Equation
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

theorem chartCoefficient_gradient
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hinv : (chartGradientMap P (G y)).comp (chartGradientMap G y) =
      ContinuousLinearMap.id ℝ _) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    chartCoefficient A G P w y (chartGradientMap G y v) =
      w y • coordinateTangentMap (fderiv ℝ P (G y)) (A (G y) v) := by
  have he : chartGradientMap P (G y) (chartGradientMap G y v) = v :=
    congrArg (fun T => T v) hinv
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply, he]
  rw [chartGradientMap_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- The actual weak divergence equation after a smooth local change of
coordinates. The transformed gradient is supplied by the bounded H¹
pullback, and no differentiability of the weak solution is assumed. -/
theorem chart_weakDivergenceEquation
    {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (p q : H1Pair m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (hq : ∀ᵐ y ∂volume, y ∈ U → q.2 y = chartGradientMap G y (p.2 (G y)))
    (he : WeakDivergenceEquation (V ∩ Ω) (fun z => A z (p.2 z)) f) :
    WeakDivergenceEquation (U ∩ G ⁻¹' Ω)
      (fun y => chartCoefficient A G P w y (q.2 y))
      (fun y => w y * f (G y)) := by
  have hmap : MapsTo G (U ∩ G ⁻¹' Ω) (V ∩ Ω) := fun y hy => ⟨hGU hy.1, hy.2⟩
  have hpmap : MapsTo P (V ∩ Ω) (U ∩ G ⁻¹' Ω) := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hraw := (weakDivergenceEquation_iff_weakFluxEquation _ _ _).mp he
  have ht := hraw.pullback volume (hU.inter (hΩ.preimage hG.continuous)) (hV.inter hΩ)
    (hVb.subset inter_subset_left) hG hP hmap hpmap
    (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1)
  have hv : WeakDivergenceEquation (U ∩ G ⁻¹' Ω)
      (fun y => |(fderiv ℝ G y).det| • coordinateTangentMap (fderiv ℝ P (G y))
        (A (G y) (p.2 (G y)))) (fun y => |(fderiv ℝ G y).det| * f (G y)) := by
    apply (weakDivergenceEquation_iff_weakFluxEquation _ _ _).mpr
    exact ht
  apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hv Subset.rfl
  · filter_upwards [hq] with y hy
    intro hyU
    rw [hy hyU.1, chartCoefficient_gradient A G P w y
      (chartGradientMap_inverse hU hV (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hGU hPG hGP hyU.1),
      hw y hyU.1]
  · exact Eventually.of_forall (fun y hy => by rw [hw y hy.1])

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_Ellipticity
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

theorem chartCoefficient_elliptic
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) {lam c M : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hM : 0 < M) (hw : c ≤ w y)
    (hCM : ‖chartGradientMap G y‖ ≤ M)
    (hinv : (chartGradientMap G y).comp (chartGradientMap P (G y)) =
      ContinuousLinearMap.id ℝ _)
    (hA : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A (G y) v) v) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    (c * lam / M^2) * ‖v‖^2 ≤ inner ℝ (chartCoefficient A G P w y v) v := by
  let z := chartGradientMap P (G y) v
  have he : chartGradientMap G y z = v := congrArg (fun T => T v) hinv
  have hn : ‖v‖ ≤ M * ‖z‖ := by
    rw [← he]
    exact (chartGradientMap G y).le_opNorm z |>.trans
      (mul_le_mul_of_nonneg_right hCM (norm_nonneg z))
  have hs : ‖v‖^2 ≤ M^2 * ‖z‖^2 := by nlinarith [norm_nonneg v, norm_nonneg z]
  have hcz : c * lam * ‖z‖^2 ≤ w y * inner ℝ (A (G y) z) z := by
    calc
      c * lam * ‖z‖^2 = c * (lam * ‖z‖^2) := by ring
      _ ≤ c * inner ℝ (A (G y) z) z := mul_le_mul_of_nonneg_left (hA z) hc
      _ ≤ w y * inner ℝ (A (G y) z) z :=
        mul_le_mul_of_nonneg_right hw ((mul_nonneg hlam (sq_nonneg _)).trans (hA z))
  rw [chartCoefficient_form]
  calc
    (c * lam / M^2) * ‖v‖^2 = (c * lam * ‖v‖^2) / M^2 := by ring
    _ ≤ (c * lam * (M^2 * ‖z‖^2)) / M^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hlam)) (sq_nonneg M)
    _ = c * lam * ‖z‖^2 := by field_simp
    _ ≤ w y * inner ℝ (A (G y) z) z := hcz

/-- A single smooth signed determinant equals the positive volume
Jacobian near every nonsingular chart point. -/
theorem exists_smooth_positive_chartWeight
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hPG : ∀ y ∈ U, P (G y) = y)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) :
    ∃ (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (c : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ 0 < c ∧
      (∀ y ∈ W, c ≤ w y ∧ w y = |(fderiv ℝ G y).det|) := by
  have hd := contDiff_chartJacobian hG
  have hn := chartJacobian_ne_zero hU (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hPG hx
  rcases lt_or_gt_of_ne hn with hn | hn
  · let c := -(fderiv ℝ G x).det / 2
    let W := U ∩ {y | (fderiv ℝ G y).det < -c}
    refine ⟨W, fun y => -(fderiv ℝ G y).det, c, hU.inter (isOpen_lt hd.continuous continuous_const),
      ⟨hx, ?_⟩, inter_subset_left, hd.neg, ?_, ?_⟩
    · dsimp [c] <;> linarith
    · dsimp [c] <;> linarith
    · intro y hy
      have hc : 0 < c := by dsimp [c] <;> linarith
      have hdy : (fderiv ℝ G y).det < -c := hy.2
      refine ⟨by dsimp only <;> linarith, ?_⟩
      rw [abs_of_neg (show (fderiv ℝ G y).det < 0 by linarith)]
  · let c := (fderiv ℝ G x).det / 2
    let W := U ∩ {y | c < (fderiv ℝ G y).det}
    refine ⟨W, fun y => (fderiv ℝ G y).det, c, hU.inter (isOpen_lt continuous_const hd.continuous),
      ⟨hx, ?_⟩, inter_subset_left, hd, ?_, ?_⟩
    · dsimp [c] <;> linarith
    · dsimp [c] <;> linarith
    · intro y hy
      have hc : 0 < c := by dsimp [c] <;> linarith
      refine ⟨le_of_lt hy.2, ?_⟩
      rw [abs_of_pos (hc.trans hy.2)]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_LocalEllipticity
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

theorem exists_chart_local_ellipticity
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPG : ∀ y ∈ U, P (G y) = y)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) :
    ∃ (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (lam' : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ 0 < lam' ∧
      (∀ y ∈ W, w y = |(fderiv ℝ G y).det|) ∧
      (∀ y ∈ W, ∀ v, lam' * ‖v‖^2 ≤ inner ℝ (chartCoefficient A G P w y v) v) := by
  obtain ⟨W, w, c, hW, hxW, hWU, hw, hc, hwc⟩ :=
    exists_smooth_positive_chartWeight hU hG hP hPG hx
  let M := ‖chartGradientMap G x‖ + 1
  have hM : 0 < M := by dsimp [M] <;> positivity
  let W' := W ∩ {y | ‖chartGradientMap G y‖ < M}
  refine ⟨W', w, c * lam / M^2,
    hW.inter (isOpen_lt (continuous_chartGradientMap (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).norm continuous_const),
    ⟨hxW, by dsimp [M] <;> linarith⟩, inter_subset_left.trans hWU, hw,
    div_pos (mul_pos hc hlam) (sq_pos_of_pos hM), ?_, ?_⟩
  · intro y hy
    exact (hwc y hy.1).2
  · intro y hy v
    exact chartCoefficient_elliptic A G P w y hlam.le hc.le hM (hwc y hy.1).1
      (le_of_lt hy.2) (chartGradientMap_inverse_other hU (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
        (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hPG (hWU hy.1)) (hell _ (hGU (hWU hy.1))) v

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

theorem traceLower_le_traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) : traceLower x j r s ≤ traceUpper x j r t := by
  intro i
  by_cases hij : i = j
  · subst i
    simpa [traceLower, traceUpper] using hst
  · simp only [traceLower, traceUpper, Function.update_of_ne hij]
    linarith

theorem traceBox_volume (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) :
    volume.real (Icc (traceLower x j r s) (traceUpper x j r t)) = (t - s) * (2 * r) ^ m := by
  rw [Measure.real, Real.volume_Icc_pi_toReal (traceLower_le_traceUpper x j hr hst),
    Fin.prod_univ_succAbove _ j]
  simp only [traceLower, traceUpper, Function.update_self]
  have h (i : Fin m) : j.succAbove i ≠ j := j.succAbove_ne i
  simp only [Function.update_of_ne (h _)]
  simp_rw [show ∀ i : Fin m, x (j.succAbove i) + r - (x (j.succAbove i) - r) = 2 * r by
    intro i; ring]
  simp

theorem traceBox_subset_closedBall (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    (hx : x j = 0) {r s t : ℝ} (hr : 0 ≤ r) (hs : -r ≤ s) (ht : t ≤ r) :
    Icc (traceLower x j r s) (traceUpper x j r t) ⊆ Metric.closedBall x r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hlo := hy.1 i
  have hhi := hy.2 i
  by_cases hij : i = j
  · subst i
    simp only [traceLower, traceUpper, Function.update_self] at hlo hhi
    simp only [Pi.sub_apply, hx, sub_zero]
    exact ⟨hs.trans hlo, hhi.trans ht⟩
  · simp only [traceLower, traceUpper, Function.update_of_ne hij] at hlo hhi
    simp only [Pi.sub_apply]
    constructor <;> linarith

theorem traceBox_positive (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hs : 0 < s) :
    Icc (traceLower x j r s) (traceUpper x j r t) ⊆ {y | 0 < y j} := by
  intro y hy
  have hlo := hy.1 j
  simp only [traceLower, Function.update_self] at hlo
  exact hs.trans_le hlo

theorem traceBox_mono_lower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s s' t : ℝ} (hss : s ≤ s') :
    Icc (traceLower x j r s') (traceUpper x j r t) ⊆
      Icc (traceLower x j r s) (traceUpper x j r t) := by
  apply Icc_subset_Icc _ le_rfl
  intro i
  by_cases hij : i = j
  · subst i
    simpa [traceLower] using hss
  · simp [traceLower, hij]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_BoundaryTraceEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Green

variable {m : ℕ}

theorem cell_weighted_energy_lower
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (a j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) =
      -(∫ x in Icc a b, 2 * u x * (x j - b j) * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ :=
    fun i x ↦ if i = j then x j - b j else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa [F] using (contDiff_apply ℝ ℝ j).sub
        (contDiff_const : ContDiff ℝ 1 (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ b j))
    · simpa only [F, ite_eq_right hi] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ)))
  have hdF (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 1 := by
    have hj : HasFDerivAt (F j)
        (ContinuousLinearMap.proj j : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) x := by
      simpa [F] using
        (ContinuousLinearMap.proj j : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ).hasFDerivAt.sub_const (b j)
    rw [Finset.sum_eq_single j]
    · rw [hj.fderiv]
      simp
    · intro i _ hij
      simp [F, hij]
    · simp
  have hdu (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ (fun y ↦ u y ^ 2) x (Pi.single j 1) =
        2 * u x * fderiv ℝ u x (Pi.single j 1) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hid := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF (hu.pow 2) (by
    intro i y hy
    by_cases hij : i = j
    · subst i
      simp [F, hzero y hy]
    · simp [F, hij])
  simp only [hdF, mul_one] at hid
  convert hid using 2
  all_goals try with_reducible_and_instances rfl
  congr 1
  funext x
  simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, hdu]
  ring

theorem cell_poincare_lower
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (a j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) ≤
      4 * (b j - a j) ^ 2 * (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) := by
  let d := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hd : Continuous d := OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)
  have hsq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) :=
    (hu.continuous.pow 2).integrableOn_Icc
  have hdsq : IntegrableOn (fun x ↦ d x ^ 2) (Icc a b) := (hd.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun x ↦ -(2 * u x * (x j - b j) * d x)) (Icc a b) :=
    ((((continuous_const.mul hu.continuous).mul ((continuous_apply j).sub continuous_const)).mul
      hd).neg).integrableOn_Icc
  have hbnd (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Icc a b) :
      -(2 * u x * (x j - b j) * d x) ≤
        (1 / 2 : ℝ) * u x ^ 2 + 2 * (b j - a j) ^ 2 * d x ^ 2 := by
    have ht : 0 ≤ b j - x j := sub_nonneg.mpr (hx.2 j)
    have htL : b j - x j ≤ b j - a j := sub_le_sub_left (hx.1 j) _
    have hL : (x j - b j) ^ 2 ≤ (b j - a j) ^ 2 := by
      nlinarith [pow_le_pow_left₀ ht htL 2]
    have hs := sq_nonneg (u x + 2 * (x j - b j) * d x)
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (d x))
    nlinarith
  have hi := setIntegral_mono_on hw
    ((hsq.const_mul (1 / 2 : ℝ)).add (hdsq.const_mul (2 * (b j - a j) ^ 2)))
    measurableSet_Icc hbnd
  simp only [Pi.add_apply] at hi
  rw [integral_neg, ← cell_weighted_energy_lower a b hab j hu hzero,
    integral_add (hsq.const_mul (1 / 2 : ℝ))
      (hdsq.const_mul (2 * (b j - a j) ^ 2)), integral_const_mul, integral_const_mul] at hi
  change (∫ x in Icc a b, u x ^ 2) ≤
    4 * (b j - a j) ^ 2 * (∫ x in Icc a b, d x ^ 2)
  linarith

section Indicator
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}

theorem indicatorL2_ae (s : Set X) (hs : MeasurableSet s) (u : Lp E 2 μ) :
    indicatorL2 s hs u =ᵐ[μ] s.indicator u := by
  filter_upwards [fieldMultiplierCLM_ae (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E)
    (aestronglyMeasurable_const.indicator hs) (M := 1)
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · simp only [indicator_of_notMem hx, norm_zero, zero_le_one]) u] with x hx
  rw [show indicatorL2 s hs u x = (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E) x (u x) from hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

end Indicator

section IndicatorEnergy
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}

theorem norm_sq_indicatorL2
    (s : Set X) (hs : MeasurableSet s) (u : Lp E 2 μ) :
    ‖indicatorL2 s hs u‖ ^ 2 = ∫ x in s, ‖u x‖ ^ 2 ∂μ := by
  have hn : ‖indicatorL2 s hs u‖ ^ 2 = ∫ x, ‖indicatorL2 s hs u x‖ ^ 2 ∂μ := by
    simpa only [Lp.toLp_coeFn] using OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral (Lp.memLp (indicatorL2 s hs u))
  rw [hn]
  calc
    _ = ∫ x, s.indicator (fun y ↦ ‖u y‖ ^ 2) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [indicatorL2_ae s hs u] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    _ = _ := integral_indicator hs
end IndicatorEnergy

theorem H1Zero.strip_energy
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (ha : a j = 0) :
    (∫ x in Icc a b, (p.1 x) ^ 2) ≤ 4 * (b j) ^ 2 * ‖p.2‖ ^ 2 := by
  have hc : IsClosed {q : H1Pair m |
      ‖indicatorL2 (Icc a b) measurableSet_Icc q.1‖ ^ 2 ≤ 4 * (b j) ^ 2 * ‖q.2‖ ^ 2} :=
    isClosed_le (((indicatorL2 (Icc a b) measurableSet_Icc).continuous.comp continuous_fst).norm.pow 2)
      (continuous_const.mul (continuous_snd.norm.pow 2))
  have hbound : ‖indicatorL2 (Icc a b) measurableSet_Icc p.1‖ ^ 2 ≤
      4 * (b j) ^ 2 * ‖p.2‖ ^ 2 := by
    apply closure_minimal (s := smoothH1Graph {x | 0 < x j}) _ hc hp
    rintro q ⟨u, hu, hs, hsub, rfl⟩
    change ‖indicatorL2 (Icc a b) measurableSet_Icc (smoothH1Pair u hu hs).1‖ ^ 2 ≤ _
    rw [norm_sq_indicatorL2]
    have hv : (∫ x in Icc a b, ‖(smoothH1Pair u hu hs).1 x‖ ^ 2) =
        ∫ x in Icc a b, u x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (smoothH1Pair_value_ae u hu hs)] with x hx
      simp only [hx, Real.norm_eq_abs, sq_abs]
    rw [hv]
    have hz : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        u (j.insertNth (a j) y) = 0 := by
      intro y _
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := hsub h
      simp [ha] at hh
    have hP := cell_poincare_lower a b hab j (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hz
    rw [ha, sub_zero] at hP
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hd : Integrable (fun x ↦ ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm
        ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).aestronglyMeasurable)).mp
        ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
          (hasCompactSupport_cellGradient hs))
    calc
      _ ≤ ∫ x in Icc a b, ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2 := by
        apply setIntegral_mono_on
          ((OAI.Analysis.PDE.Green.continuous_directional (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) _).pow 2).integrableOn_Icc
          hd.integrableOn measurableSet_Icc
        intro x _
        simpa only [Real.norm_eq_abs, sq_abs, OAI.Analysis.PDE.Variational.cellGradient, WithLp.ofLp_toLp, Pi.pow_apply] using
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (OAI.Analysis.PDE.Variational.cellGradient u x) j) 2
      _ ≤ ∫ x, ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2 :=
        setIntegral_le_integral hd (ae_of_all _ fun x ↦ sq_nonneg _)
      _ = ‖(smoothH1Pair u hu hs).2‖ ^ 2 := by
        symm
        exact OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral
          ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).memLp_of_hasCompactSupport
            (hasCompactSupport_cellGradient hs))
  rw [norm_sq_indicatorL2] at hbound
  simpa only [Real.norm_eq_abs, sq_abs] using hbound

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_BoundaryTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The genuine zero-boundary graph completion has zero pointwise boundary
values whenever a local continuous representative exists on the positive side.
Only continuity at the boundary point is used. -/
theorem H1Zero.halfspace_boundary_value_zero_within
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousWithinAt u {x | 0 < x j} x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 := by
  by_contra hne
  let c : ℝ := (u x₀) ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hne)
  have hclt : c < (u x₀) ^ 2 := by dsimp [c] <;> nlinarith [sq_pos_of_ne_zero hne]
  have hn : {x : OAI.Analysis.PDE.Variational.CellCoordinates m | c < (u x) ^ 2} ∈ 𝓝[{x | 0 < x j}] x₀ :=
    (hu.pow 2).eventually (Ioi_mem_nhds hclt)
  obtain ⟨O, hO, hOsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hO (hU.mem_nhds hxU))
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : ∀ x ∈ Metric.closedBall x₀ r, 0 < x j → x ∈ U ∧ c ≤ (u x) ^ 2 := by
    intro x hx hxpos
    have hxb : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp [r] <;> linarith)
    have ht := hball hxb
    exact ⟨ht.2, (hOsub ⟨ht.1, hxpos⟩).le⟩
  let D : ℝ := c * (2 * r) ^ m / 2
  have hD : 0 < D := by dsimp [D] <;> positivity
  let G : ℝ := ‖p.2‖ ^ 2
  have hG : 0 ≤ G := sq_nonneg _
  let t : ℝ := min r (D / (8 * (G + 1)))
  have ht : 0 < t := lt_min hr (div_pos hD (by positivity))
  have htr : t ≤ r := min_le_left _ _
  have htD : t * (8 * (G + 1)) ≤ D :=
    (le_div_iff₀ (by positivity : 0 < 8 * (G + 1))).mp (min_le_right _ _)
  let a₀ := traceLower x₀ j r 0
  let a₁ := traceLower x₀ j r (t / 2)
  let b := traceUpper x₀ j r t
  have hab : a₀ ≤ b := traceLower_le_traceUpper x₀ j hr.le ht.le
  have hsmall : Icc a₁ b ⊆ Icc a₀ b := traceBox_mono_lower x₀ j (by positivity)
  have hsmallball : Icc a₁ b ⊆ Metric.closedBall x₀ r :=
    traceBox_subset_closedBall x₀ j hxj hr.le (by linarith) htr
  have hsmallpos : Icc a₁ b ⊆ {x | 0 < x j} := traceBox_positive x₀ j (half_pos ht)
  have hpint : Integrable (fun x ↦ (p.1 x) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p.1)).mp (Lp.memLp p.1)
  have hmass : volume.real (Icc a₁ b) * c ≤ ∫ x in Icc a₁ b, (p.1 x) ^ 2 := by
    calc
      _ = ∫ _x in Icc a₁ b, c := by simp [Measure.real, smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_ae (continuous_const.integrableOn_Icc) hpint.integrableOn
        filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem measurableSet_Icc] with x hx hxs
        have hl := hclosed x (hsmallball hxs) (hsmallpos hxs)
        rw [hx ⟨hsmallpos hxs, hl.1⟩]
        exact hl.2
  have hmono : (∫ x in Icc a₁ b, (p.1 x) ^ 2) ≤ ∫ x in Icc a₀ b, (p.1 x) ^ 2 :=
    setIntegral_mono_set hpint.integrableOn (ae_of_all _ fun x ↦ sq_nonneg _)
      (ae_of_all _ fun _ hx ↦ hsmall hx)
  have hupper := OAI.Analysis.PDE.Weak.H1Zero.strip_energy j hp a₀ b hab (by simp [a₀, traceLower])
  have hvolume : volume.real (Icc a₁ b) = (t - t / 2) * (2 * r) ^ m :=
    traceBox_volume x₀ j hr.le (by linarith)
  rw [hvolume] at hmass
  have hmain : t * D ≤ 4 * t ^ 2 * G := by
    calc
      _ = ((t - t / 2) * (2 * r) ^ m) * c := by dsimp [D] <;> ring
      _ ≤ _ := by simpa only [b, traceUpper, Function.update_self, G] using
        hmass.trans (hmono.trans hupper)
  have hcancel : D ≤ 4 * t * G := by nlinarith
  nlinarith

theorem H1Zero.halfspace_boundary_value_zero
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousAt u x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 :=
  OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero_within j hp hU hxU hxj hu.continuousWithinAt heq

theorem H1Zero.halfspace_boundary_zero_on
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousOn u U)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    ∀ x ∈ U, x j = 0 → u x = 0 := by
  intro x hx hxj
  exact OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero j hp hU hx hxj
    (hu.continuousAt (hU.mem_nhds hx)) heq

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_Equation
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

theorem contDiff_one_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient u) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (Pi.single i 1))
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- The C² representative of a genuine H¹ weak solution satisfies the
classical elliptic equation at every point, with its actual classical gradient. -/
theorem classical_equation_of_H1_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ 1 A)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 2 u)
    (hpu : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    (∀ᵐ x ∂volume, x ∈ Ω → p.2 x = OAI.Analysis.PDE.Variational.cellGradient u x) ∧
      ∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x := by
  have hgrad := OAI.Analysis.PDE.Weak.H1Zero.gradient_eq_of_value_eq hΩ hp u (hu.of_le (by norm_num)) hpu
  refine ⟨hgrad, ?_⟩
  have he' : WeakDivergenceEquation Ω (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (subset_refl _)
    · filter_upwards [hgrad] with x hx
      intro hxs
      rw [hx hxs]
    · filter_upwards [hfg] with x hx
      exact fun hxs ↦ (hx hxs).symm
  exact he'.classical_eq hΩ (hA.clm_apply (contDiff_one_cellGradient hu)) hg

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_BoundaryClassical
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

/-- A genuine weak halfspace Dirichlet solution has a local classical
representative of any prescribed finite order at least two, satisfying both
the pointwise interior PDE and the pointwise zero boundary condition. -/
theorem halfspace_weak_solution_classical_dirichlet
    (j : Fin (m + 1))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) (hq : 2 ≤ q) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x j})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x j} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      (∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ V → p.1 x = w x) ∧
      (∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ V → p.2 x = OAI.Analysis.PDE.Variational.cellGradient w x) ∧
      (∀ x ∈ {x | 0 < x j} ∩ V,
        -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient w y)) x = g x) ∧
      (∀ x ∈ V, x j = 0 → w x = 0) := by
  obtain ⟨V, w, hV, hxV, hVU, hw, heq⟩ :=
    OAI.Analysis.Normed.Function.Sobolev.halfspace_weak_solution_contDiff_representative
      j A hA hlam q hU hell p hp f g hg hfg he hx₀
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < x j}) (t := smoothH1Graph univ) _ hp
    rintro v ⟨u, hu, hs, _, rfl⟩
    exact ⟨u, hu, hs, subset_univ _, rfl⟩
  have hsub : {x | 0 < x j} ∩ V ⊆ {x | 0 < x j} ∩ U :=
    fun _ hx ↦ ⟨hx.1, hVU hx.2⟩
  have heV : WeakDivergenceEquation ({x | 0 < x j} ∩ V) (fun x ↦ A x (p.2 x)) f := by
    intro φ hφ hs hφV
    exact he φ hφ hs (hφV.trans hsub)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by exact_mod_cast hq)
  obtain ⟨hgrad, hpde⟩ := classical_equation_of_H1_representative
    ((isOpen_lt continuous_const (continuous_apply j)).inter hV)
    A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) p hpall f g hg.continuous
    (hfg.mono fun x hx hxs ↦ hx (hsub hxs)) heV w hw2 heq
  exact ⟨V, w, hV, hxV, hVU, hw, heq, hgrad, hpde,
    OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_zero_on j hp hV hw.continuous.continuousOn heq⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_Regularity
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

/-- The genuine weak solution becomes classical up to the flattened
boundary. The original equation need only hold on a neighborhood of the
point, independently of the artificial support boundary of the H¹ pair. -/
theorem chart_weak_solution_classical
    (k : Fin (m+1)) {U V Ω W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (hflat : ∀ y ∈ U, G y ∈ Ω ↔ 0 < y k)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero (V ∩ Ω))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ Ω) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) (hxW : G x ∈ W) :
    ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ContDiff ℝ q u ∧
      (∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ O → p.1 (G y) = u y) ∧
      (∀ y ∈ O, y k = 0 → u y = 0) := by
  obtain ⟨T, hTv, hTg, hT0⟩ := exists_chartH1Pullback hU hV hUb hVb hG hP hGU hPV hPG hGP
  let p' := T p
  have hp' : p' ∈ H1Zero {y | 0 < y k} := by
    have hpt := hT0 (V ∩ Ω) inter_subset_left p hp
    apply closure_mono (s := smoothH1Graph (U ∩ G ⁻¹' (V ∩ Ω)))
      (t := smoothH1Graph {y | 0 < y k}) _ hpt
    rintro a ⟨v, hv, hvs, hvsub, rfl⟩
    refine ⟨v, hv, hvs, ?_, rfl⟩
    intro y hy
    have hh := hvsub hy
    exact (hflat y hh.1).mp hh.2.2
  have hgrad : ∀ᵐ y ∂volume, y ∈ U → p'.2 y = chartGradientMap G y (p.2 (G y)) := by
    filter_upwards [hTg p] with y hy
    intro hyU
    simpa only [indicator_of_mem hyU] using hy
  obtain ⟨Ue, w, lam', hUe, hxUe, hUeU, hw, hlam', hwe, hBe⟩ :=
    exists_chart_local_ellipticity hU hG hP hGU hPG A hlam hell hx
  let U₀ := Ue ∩ G ⁻¹' W
  let V₀ := V ∩ P ⁻¹' U₀
  have hU₀ : IsOpen U₀ := hUe.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter (hU₀.preimage hP.continuous)
  have hU₀U : U₀ ⊆ U := inter_subset_left.trans hUeU
  have hx₀ : x ∈ U₀ := ⟨hxUe, hxW⟩
  have hG₀ : MapsTo G U₀ V₀ := by
    intro y hy
    exact ⟨hGU (hU₀U hy), by simpa only [mem_preimage, hPG y (hU₀U hy)] using hy⟩
  have hP₀ : MapsTo P V₀ U₀ := fun _ hz => hz.2
  have hV₀W : V₀ ⊆ W := by
    intro z hz
    have hh : G (P z) ∈ W := hz.2.2
    simpa only [hGP z hz.1] using hh
  have he₀ : WeakDivergenceEquation (V₀ ∩ Ω) (fun z => A z (p.2 z)) g := by
    intro φ hφ hs hsub
    exact he φ hφ hs (hsub.trans (fun z hz => ⟨hV₀W hz.1, hz.2⟩))
  have htrans := chart_weakDivergenceEquation hU₀ hV₀ hΩ
    (hVb.subset inter_subset_left) hG hP hG₀ hP₀
    (fun y hy => hPG y (hU₀U hy)) (fun z hz => hGP z hz.1) A p p' g w
    (fun y hy => hwe y hy.1)
    (hgrad.mono (fun y hy hz => hy (hU₀U hz))) he₀
  have hdom : U₀ ∩ G ⁻¹' Ω = {y | 0 < y k} ∩ U₀ := by
    ext y
    exact ⟨fun hy => ⟨(hflat y (hU₀U hy.1)).mp hy.2, hy.1⟩,
      fun hy => ⟨hy.2, (hflat y (hU₀U hy.2)).mpr hy.1⟩⟩
  rw [hdom] at htrans
  obtain ⟨θ, U₁, hU₁, hxU₁, hU₁₀, hθ, hθs, _, _, hθone⟩ :=
    exists_cutoff_with_open_plateau hU₀ hx₀
  let g' := fun y => w y * g (G y)
  have hg' : ContDiff ℝ ∞ g' := hw.mul (hg.comp hG)
  have hfmem : MemLp (fun y => θ y * g' y) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hθ.mul hg').continuous.memLp_of_hasCompactSupport hθs.mul_right
  let f' := hfmem.toLp (fun y => θ y * g' y)
  have hfg : ∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ U₁ → f' y = g' y := by
    filter_upwards [hfmem.coeFn_toLp] with y hy
    intro hyU
    rw [hy, hθone y hyU.2, one_mul]
  have he' : WeakDivergenceEquation ({y | 0 < y k} ∩ U₁)
      (fun y => chartCoefficient A G P w y (p'.2 y)) f' := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on htrans (inter_subset_inter_right _ hU₁₀)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · exact hfg
  obtain ⟨O, u, hO, hxO, hO₁, hu, hval, _, _, hzero⟩ :=
    halfspace_weak_solution_classical_dirichlet k (chartCoefficient A G P w)
      (contDiff_chartCoefficient hA hG hP hw) hlam' q hq hU₁
      (fun y hy => hBe y (hU₁₀ hy).1) p' hp' f' g' hg' hfg he' hxU₁
  refine ⟨O, u, hO, hxO, hO₁.trans (hU₁₀.trans hU₀U), hu, ?_, hzero⟩
  filter_upwards [hTv p, hval] with y hy hv
  intro hyO
  have hyU := hU₀U (hU₁₀ (hO₁ hyO.2))
  have hpv : p'.1 y = p.1 (G y) := by simpa only [indicator_of_mem hyU] using hy
  exact hpv.symm.trans (hv hyO)

end OAI.Analysis.PDE.Weak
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

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SmoothInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuinely smooth inverse chart on a fixed neighborhood.  Smoothness
at the base point alone is not used as a substitute for this assertion. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem exists_smooth_inverse_chart
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := OAI.Analysis.PDE.Green.contDiff_cutoff_smul isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_NormalCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem continuousLinearForm_exists_pivot (g : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ k : Fin (m+1), g (Pi.single k 1) ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hg
  ext y
  have hy : y = ∑ j, y j • Pi.single j 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hy, map_sum]
  simp only [map_smul, hn, smul_zero, Finset.sum_const_zero, zero_apply]

/-- A regular real normal can be made a coordinate without requiring an
orthogonal frame. The chosen sign maps a negative sublevel to a positive
coordinate halfspace. -/
theorem exists_coordinate_normalizer (g : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (k : Fin (m+1)) (L : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m),
      ∀ y, (L y) k = -g y := by
  obtain ⟨k, hk⟩ := continuousLinearForm_exists_pivot g hg
  let e : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single k 1
  let p : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    ContinuousLinearMap.id ℝ _ + (-g - p).smulRight e
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    ContinuousLinearMap.id ℝ _ + ((g e)⁻¹ • (-p - g)).smulRight e
  have hA (y) : A y = y + (-g y - y k) • e := rfl
  have hB (y) : B y = y + ((g e)⁻¹ * (-y k - g y)) • e := rfl
  have he : e k = 1 := by simp [e]
  have hge : g e ≠ 0 := hk
  have hab (y) : A (B y) = y := by
    rw [hA, hB]
    simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, he, mul_one]
    have hc : - (g y + (g e)⁻¹ * (-y k - g y) * g e) -
        (y k + (g e)⁻¹ * (-y k - g y)) = -((g e)⁻¹ * (-y k - g y)) := by
      field_simp
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  have hba (y) : B (A y) = y := by
    rw [hB, hA]
    simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, he, mul_one]
    have hc : (g e)⁻¹ * (-(y k + (-g y - y k)) -
        (g y + (-g y - y k) * g e)) = -(-g y - y k) := by
      field_simp
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  let L : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    { toLinearEquiv :=
        { toLinearMap := A.toLinearMap
          invFun := B
          left_inv := hba
          right_inv := hab }
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  refine ⟨k, L, ?_⟩
  intro y
  change (A y) k = -g y
  rw [hA]
  simp only [Pi.add_apply, Pi.smul_apply, he, smul_eq_mul, mul_one]
  ring

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_SmoothChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Elliptic

variable {m : ℕ}

/-- A bounded genuine smooth chart taking the positive coordinate
halfspace exactly to the negative side of a regular defining function. -/
theorem exists_smooth_boundary_chart
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (k : Fin (m+1)) (U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m),
      IsOpen U ∧ IsOpen V ∧ Bornology.IsBounded U ∧ Bornology.IsBounded V ∧
      0 ∈ U ∧ x ∈ V ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧ P x = 0 ∧
      MapsTo G U V ∧ MapsTo P V U ∧
      (∀ y ∈ U, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) ∧
      (∀ y ∈ U, r (G y) - r x = -y k) := by
  let g := fderiv ℝ r x
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp (OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hreg) 1
  let P₀ := OAI.Analysis.PDE.Elliptic.flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := OAI.Analysis.PDE.Elliptic.contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := OAI.Analysis.PDE.Elliptic.flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellCoordinates m)) x :=
    OAI.Analysis.PDE.Elliptic.hasFDerivAt_flatteningMap (hr.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt w
  obtain ⟨G₀, R, V, hG₀, hR, hV, hVb, hxV, hG₀0, hG₀V, hP₀U, hPG, hGP⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  obtain ⟨k, L, hL⟩ := exists_coordinate_normalizer g hreg
  let U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := L.symm ⁻¹' ball 0 R
  let G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m := fun y => G₀ (L.symm y)
  let P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m := fun z => L (P₀ z)
  have hUb : Bornology.IsBounded U := by
    apply ((isCompact_closedBall (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) R).image L.continuous).isBounded.subset
    intro y hy
    exact ⟨L.symm y, ball_subset_closedBall hy, L.apply_symm_apply y⟩
  refine ⟨k, U, V, G, P, isOpen_ball.preimage L.symm.continuous, hV, hUb, hVb,
    ?_, hxV, hG₀.comp L.symm.contDiff, L.contDiff.comp hP₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change L.symm 0 ∈ ball 0 R
    simpa only [map_zero] using (mem_ball_self hR : (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) ∈ ball 0 R)
  · simpa only [G, map_zero] using hG₀0
  · simp only [P, hP₀x, map_zero]
  · exact fun y hy => hG₀V hy
  · intro z hz
    change L.symm (L (P₀ z)) ∈ ball 0 R
    simpa only [L.symm_apply_apply] using hP₀U hz
  · intro y hy
    change L (P₀ (G₀ (L.symm y))) = y
    rw [hPG _ hy, L.apply_symm_apply]
  · intro z hz
    change G₀ (L.symm (L (P₀ z))) = z
    rw [L.symm_apply_apply, hGP _ hz]
  · intro y hy
    have he := OAI.Analysis.PDE.Elliptic.flatteningMap_level r x g w hw (G₀ (L.symm y))
    change g (P₀ (G₀ (L.symm y))) = r (G y) - r x at he
    rw [hPG _ hy] at he
    have hn := hL (L.symm y)
    rw [L.apply_symm_apply] at hn
    linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_CurvedRegularity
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

/-- Actual smooth-coefficient Dirichlet regularity at a regular curved
boundary. It starts with the H¹ graph closure and a weak equation; no
boundary chart, trace, or higher weak derivative is an input. -/
theorem curved_boundary_weak_solution_classical
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero {z | r z < 0})
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ {z | r z < 0}) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : x ∈ W) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ContDiff ℝ q u ∧
      (∀ᵐ z ∂volume, z ∈ {z | r z < 0} ∩ O → p.1 z = u z) ∧
      (∀ z ∈ O, r z = 0 → u z = 0) := by
  obtain ⟨k, U, V, G, P, hU, hV, hUb, hVb, h0U, hxV, hG, hP, hG0, hPx,
    hGU, hPV, hPG, hGP, hlevel⟩ := exists_smooth_boundary_chart r hr x hreg
  let U₀ := U ∩ G ⁻¹' W
  let V₀ := V ∩ W
  have hU₀ : IsOpen U₀ := hU.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter hW
  have hxV₀ : x ∈ V₀ := ⟨hxV, hx⟩
  have h0U₀ : (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) ∈ U₀ := ⟨h0U, by simpa only [mem_preimage, hG0] using hx⟩
  have hG₀ : MapsTo G U₀ V₀ := fun _ hy => ⟨hGU hy.1, hy.2⟩
  have hP₀ : MapsTo P V₀ U₀ := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hflat : ∀ y ∈ U₀, G y ∈ {z | r z < 0} ↔ 0 < y k := by
    intro y hy
    have hh := hlevel y hy.1
    rw [hrx, sub_zero] at hh
    change r (G y) < 0 ↔ _
    rw [hh]
    exact neg_neg_iff_pos
  obtain ⟨η, W₀, hW₀, hxW₀, hW₀V₀, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hV₀ hxV₀
  have hηM : ∀ z, |η z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (hηrange z).1]
    exact (hηrange z).2
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hηs).exists_bound_of_continuous
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))
  let p' := cutoffH1Pair η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hK p
  have hp' : p' ∈ H1Zero (V₀ ∩ {z | r z < 0}) :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hηM hK (fun z hz => ⟨hηsub hz.1, hz.2⟩)
  have hp'eq := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on W₀ hW₀ η (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηM hK hηone p
  have hΩ : IsOpen {z | r z < 0} := isOpen_lt hr.continuous continuous_const
  have he' : WeakDivergenceEquation (W₀ ∩ {z | r z < 0}) (fun z => A z (p'.2 z)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (fun z hz => ⟨(hW₀V₀ hz.1).2, hz.2⟩)
    · filter_upwards [hp'eq] with z hz
      intro hzW
      rw [(hz hzW.1).2]
    · exact Eventually.of_forall (fun _ _ => rfl)
  obtain ⟨O₀, u₀, hO₀, h0O₀, hO₀U₀, hu₀, heq₀, hzero₀⟩ :=
    chart_weak_solution_classical k hU₀ hV₀ hΩ hW₀
      (hUb.subset inter_subset_left) (hVb.subset inter_subset_left) hG hP hG₀ hP₀
      (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1) hflat A hA hlam
      (fun z hz => hell z hz.2) p' hp' g hg he' q hq h0U₀ (by rwa [hG0])
  let O := (V₀ ∩ P ⁻¹' O₀) ∩ W₀
  let u := u₀ ∘ P
  have hO : IsOpen O := (hV₀.inter (hO₀.preimage hP.continuous)).inter hW₀
  have hxO : x ∈ O := ⟨⟨hxV₀, by simpa only [mem_preimage, hPx] using h0O₀⟩, hxW₀⟩
  have hback := chart_quasiMeasurePreserving volume hV₀ hU₀ (hUb.subset inter_subset_left)
    hP.continuous (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hP₀ hG₀ (fun z hz => hGP z hz.1) (fun y hy => hPG y hy.1)
  have heqback := (ae_restrict_iff' hV₀.measurableSet).mp (hback.ae heq₀)
  refine ⟨O, u, hO, hxO, fun z hz => hz.1.1.2, hu₀.comp (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)), ?_, ?_⟩
  · filter_upwards [heqback, hp'eq] with z hz hz'
    intro hzO
    have hzV₀ : z ∈ V₀ := hzO.2.1.1
    have hpz : P z ∈ U₀ := hP₀ hzV₀
    have hpzk : 0 < (P z) k := (hflat (P z) hpz).mp (by simpa only [hGP z hzV₀.1] using hzO.1)
    have hh := hz hzV₀ ⟨hpzk, hzO.2.1.2⟩
    rw [hGP z hzV₀.1] at hh
    exact (hz' hzO.2.2).1.symm.trans hh
  · intro z hz hrz
    apply hzero₀ (P z) hz.1.2
    have hh := hlevel (P z) (hPV hz.1.1.1)
    rw [hGP z hz.1.1.1, hrx, hrz] at hh
    linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_PeriodicRegularity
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

/-- The actual periodic variational solution has a classical zero-boundary
representative in a neighborhood of every regular boundary point,
including points on fundamental-cell seams. -/
theorem periodic_weak_solution_boundary_representative
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      ¬ r (k.insertNth (b k) y) < 0)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b {x | r x < 0} (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    (hweak : WeakDivergenceEquation {x | r x < 0}
      (fun y => A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ V, ∀ z, lam * ‖z‖^2 ≤ inner ℝ (A y z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : closure {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : closure {x | r x < 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∀ x ∈ closure {x | r x < 0} \ {x | r x < 0},
      ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen O ∧ x ∈ O ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ {x | r x < 0} ∩ O →
          v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b {x | r x < 0} _ u) y) ∧
        (∀ y ∈ (closure {x | r x < 0} \ {x | r x < 0}) ∩ O, v y = 0) := by
  intro x hx
  have hzero (z : OAI.Analysis.PDE.Variational.CellCoordinates m) (hz : z ∈ closure {x | r x < 0} \ {x | r x < 0}) :
      r z = 0 := by
    have hle : r z ≤ 0 := closure_minimal (fun y hy => le_of_lt hy)
      (isClosed_le hr.continuous continuous_const) hz.1
    have hge : 0 ≤ r z := le_of_not_gt hz.2
    linarith
  obtain ⟨U, p, F, hU, hxU, hp, he, hpe⟩ :=
    OAI.Analysis.PDE.Variational.periodicRepresentative_boundary_H1_equation J a b hab hL {x | r x < 0} hΩ k hk hface
      u A f hweak x (htrans hx.1)
  have he' : WeakDivergenceEquation ((U ∩ V) ∩ {x | r x < 0}) (fun y => A y (p.2 y)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (fun y hy => ⟨hy.2, hy.1.1⟩)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · filter_upwards [hpe, hfg] with y hy hf
      intro hyU
      exact (hf hyU.2).symm.trans (hy hyU.1.1).2.2.symm
  obtain ⟨O, v, hO, hxO, hOU, hv, hve, hvzero⟩ :=
    curved_boundary_weak_solution_classical r hr A hA hlam (hU.inter hV)
      (fun y hy => hell y hy.2) p hp g hg he' q hq
      ⟨hxU, hcoeff hx.1⟩ (hzero x hx) (hreg x (hzero x hx))
  refine ⟨O, v, hO, hxO, hv, ?_, ?_⟩
  · filter_upwards [hve, hpe] with y hy hpv
    intro hyO
    exact (hy hyO).symm.trans (hpv (hOU hyO.2).1).1
  · intro y hy
    exact hvzero y hy.2 (hzero y hy.1)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_Glue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem continuous_eqOn_of_local_ae
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x) : EqOn u v Ω := by
  have hae : u =ᵐ[volume.restrict Ω] v := by
    change ∀ᵐ x ∂volume.restrict Ω, u x = v x
    exact (ae_restrict_iff' hΩ.measurableSet).mpr heq
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hΩ hu hv

theorem contDiffOn_of_local_ae_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen Ω) {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω) (q : ℕ)
    (hlocal : ∀ x ∈ Ω, ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ V → u y = v y)) : ContDiffOn ℝ q u Ω := by
  intro x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hae⟩ := hlocal x hx
  have heq := continuous_eqOn_of_local_ae hV (hu.mono hVΩ) hv.continuous.continuousOn hae
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  exact (hv.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt

/-- Finite-order local representatives of one continuous function give a
single smooth representative; equality is pointwise on each open overlap. -/
theorem smoothOn_of_local_finite_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω)
    (hlocal : ∀ q : ℕ, ∀ x ∈ Ω,
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → u y = v y)) : ContDiffOn ℝ ∞ u Ω := by
  apply contDiffOn_infty.mpr
  intro q
  exact contDiffOn_of_local_ae_representatives hΩ hu q (hlocal q)

/-- Compatible local continuous representatives glue to one representative.
A countable open subcover is used only to combine the almost-everywhere
identities; compatibility on overlaps is pointwise. -/
theorem exists_contDiffOn_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen Ω) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (q : ℕ)
    (hlocal : ∀ x ∈ Ω, ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ V → f y = v y)) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = f y) := by
  classical
  choose V v hV hxV hVΩ hv hfv using fun a : Ω ↦ hlocal a a.property
  have hcompat (a b : Ω) : EqOn (v a) (v b) (V a ∩ V b) := by
    apply continuous_eqOn_of_local_ae ((hV a).inter (hV b))
      (hv a).continuous.continuousOn (hv b).continuous.continuousOn
    filter_upwards [hfv a, hfv b] with y ha hb
    intro hy
    exact (ha hy.1).symm.trans (hb hy.2)
  let u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun y ↦ if h : y ∈ Ω then v ⟨y, h⟩ y else 0
  have huV (a : Ω) : EqOn u (v a) (V a) := by
    intro y hy
    have hyΩ := hVΩ a hy
    change (if h : y ∈ Ω then v ⟨y, h⟩ y else 0) = v a y
    rw [dite_eq_left hyΩ]
    exact hcompat ⟨y, hyΩ⟩ a ⟨hxV ⟨y, hyΩ⟩, hy⟩
  have hu : ContDiffOn ℝ q u Ω := by
    intro x hx
    let a : Ω := ⟨x, hx⟩
    have hevent : u =ᶠ[𝓝 x] v a :=
      Filter.eventuallyEq_of_mem ((hV a).mem_nhds (hxV a)) (huV a)
    exact ((hv a).contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt
  have hcover : Ω ⊆ ⋃ a : Ω, V a := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht, htcov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover V hV hcover
  let : Countable t := ht.to_subtype
  have ha (a : t) : ∀ᵐ y ∂volume, y ∈ V a.val → u y = f y := by
    filter_upwards [hfv a.val] with y hy
    intro hyV
    exact (huV a.val hyV).trans (hy hyV).symm
  refine ⟨u, hu, ?_⟩
  filter_upwards [ae_all_iff.mpr ha] with y hy
  intro hyΩ
  obtain ⟨a, ha⟩ := mem_iUnion.mp (htcov hyΩ)
  obtain ⟨hat, hay⟩ := mem_iUnion.mp ha
  exact hy ⟨a, hat⟩ hay

theorem exists_smoothOn_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hlocal : ∀ q : ℕ, ∀ x ∈ Ω,
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → f y = v y)) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = f y) := by
  obtain ⟨u, hu, hue⟩ := exists_contDiffOn_representative hΩ f 2 (hlocal 2)
  refine ⟨u, smoothOn_of_local_finite_representatives hΩ hu.continuousOn ?_, hue⟩
  intro q x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hfv⟩ := hlocal q x hx
  refine ⟨V, v, hV, hxV, hVΩ, hv, ?_⟩
  filter_upwards [hue, hfv] with y hy hz
  intro hyV
  exact (hy (hVΩ hyV)).trans (hz hyV)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_Locality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem cellGradient_eventuallyEq {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (h : u =ᶠ[𝓝 x] v) : OAI.Analysis.PDE.Variational.cellGradient u =ᶠ[𝓝 x] OAI.Analysis.PDE.Variational.cellGradient v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  ext i
  exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1)) hy

theorem classicalDivergence_congr_of_eventuallyEq
    {H K : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (h : H =ᶠ[𝓝 x] K) : classicalDivergence H x = classicalDivergence K x := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y ↦ H y i) =ᶠ[𝓝 x] fun y ↦ K y i :=
    h.mono fun y hy ↦ congrArg (fun z : OAI.Analysis.PDE.Variational.CellVectors m ↦ z i) hy
  exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1)) hi.fderiv_eq

theorem classical_elliptic_operator_congr
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (h : u =ᶠ[𝓝 x] v) :
    classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x =
      classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x := by
  apply classicalDivergence_congr_of_eventuallyEq
  exact (cellGradient_eventuallyEq h).mono fun y hy ↦ congrArg (A y) hy

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_GlobalProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [SecondCountableTopology X] in
/-- Local weak derivatives become global after multiplication by an operator
field supported within the local domain. -/
theorem HasWeakDirectionalDerivativeOn.operator_apply_global
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hAs : tsupport A ⊆ Ω)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivative μ v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsub : tsupport B ⊆ Ω := by
    apply Subset.trans ?_ hAs
    apply closure_minimal _ (isClosed_tsupport A)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero, zero_apply]
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D := hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SupportedRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem SupportedRegularity.support {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularity K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1

omit [CompleteSpace E] in
theorem SupportedRegularity.add {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K k u) (hv : SupportedRegularity K k v) :
    SupportedRegularity K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩

/-- A smooth compactly supported coefficient localizes a finite weak
derivative hierarchy, including the support of every resulting derivative. -/
theorem WeakRegularity.compact_operator_mul
    {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hs : HasCompactSupport A) (hK : tsupport A ⊆ K) (hΩ : tsupport A ⊆ Ω)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    SupportedRegularity K k
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero =>
    filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) u] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hM) u] with x hx
      intro hn
      rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi := contDiff_coordinateDerivative hA i
    have hAs : HasCompactSupport (coordinateDerivative A i) := hs.fderiv_apply ℝ _
    have hAsub : tsupport (coordinateDerivative A i) ⊆ tsupport A :=
      tsupport_fderiv_apply_subset ℝ _
    obtain ⟨D, hD⟩ := (smoothBounded_of_hasCompactSupport hAi hAs).bound
    let ag := fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := (hd.operator_apply_global volume A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hΩ u g).on (Ω := univ)
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hs hK hΩ hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hAs
          (hAsub.trans hK) (hAsub.trans hΩ) hD)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_DerivativeFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem supportedDerivativeChoice_spec {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K (k + 1) u) (i : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume univ (Pi.single i 1) u (supportedDerivativeChoice K k u i) ∧
      SupportedRegularity K k (supportedDerivativeChoice K k u i) := by
  unfold supportedDerivativeChoice
  rw [dite_eq_left hu]
  exact Classical.choose_spec (hu.2 i)

omit [CompleteSpace E] in
theorem weakDerivativeWord_regular {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K k u) (α : List (Fin (m + 1))) (hα : α.length ≤ k) :
    SupportedRegularity K (k - α.length) (weakDerivativeWord K k u α) := by
  induction α with
  | nil => simpa only [weakDerivativeWord, List.length_nil, Nat.sub_zero] using hu
  | cons i α ih =>
    have hlt : α.length < k := hα
    have ht : α.length ≤ k := hlt.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    have hr := ih ht
    rw [heq] at hr
    exact (supportedDerivativeChoice_spec hr i).2

omit [CompleteSpace E] in
theorem supportedRegularity_derivative_family {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularity K k u) :
    ∃ U : List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)), U [] = u ∧
      (∀ α, α.length ≤ k → ∀ᵐ x ∂volume, x ∉ K → U α x = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  refine ⟨weakDerivativeWord K k u, rfl, ?_, ?_⟩
  · intro α hα
    exact (weakDerivativeWord_regular hu α hα).support
  · intro α hα i
    have hr := weakDerivativeWord_regular hu α hα.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    rw [heq] at hr
    have hd := (supportedDerivativeChoice_spec hr i).1
    intro φ hφ hs
    exact hd φ hφ hs (subset_univ _)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_LocalFamily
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

/-- A local weak derivative hierarchy has a compactly supported global
representative hierarchy agreeing with the original field near the point. -/
theorem weakRegularity_local_family
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω)
    {k : ℕ} {u : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ᵐ y ∂volume, y ∈ V → U [] y = u y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨η, V, hV, hxV, hVΩ, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ →L[ℝ] ℝ := fun y ↦ η y • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := hη.smul contDiff_const
  have hAs : HasCompactSupport A := hηs.smul_right
  have hAsub : tsupport A ⊆ tsupport η := tsupport_smul_subset_left η _
  obtain ⟨M, hM⟩ := (smoothBounded_of_hasCompactSupport hA hAs).bound
  let v := fieldMultiplierCLM (μ := volume) A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u
  have hv : SupportedRegularity (tsupport η) k v :=
    hu.compact_operator_mul A hA hAs hAsub (hAsub.trans hηsub) hM
  obtain ⟨U, hU, hUs, hUd⟩ := supportedRegularity_derivative_family hv
  refine ⟨V, tsupport η, U, hV, hxV, hVΩ, hηs, hηsub, ?_, hUs, hUd⟩
  rw [hU]
  filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u] with y hy
  intro hyV
  rw [hy]
  change η y * u y = u y
  rw [hηone y hyV, one_mul]

/-- The actual weak elliptic equation with smooth local data supplies the
complete compactly supported derivative family used in Sobolev embedding. -/
theorem smooth_elliptic_local_derivative_family
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ᵐ y ∂volume, y ∈ V → U [] y = p.1 y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨W, hW, hxW, hWΩ, hreg⟩ := smooth_interior_regular_near_point
    A hA hlam k hΩ hell p hp f g hg hfg he hx
  obtain ⟨V, K, U, hV, hxV, hVW, hK, hKW, hU, hUs, hUd⟩ :=
    weakRegularity_local_family hW hxW hreg.value.pred
  exact ⟨V, K, U, hV, hxV, hVW.trans hWΩ, hK, hKW.trans hWΩ, hU, hUs, hUd⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_SobolevEllipticInterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

/-- Interior weak-to-classical regularity at the level of representatives.
The C^q function is obtained from the actual weak equation, by weak derivative
iteration and Fourier Sobolev embedding. -/
theorem smooth_elliptic_contDiff_local_representative {m : ℕ} (q : ℕ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q u ∧
      (∀ᵐ y ∂volume, y ∈ V → p.1 y = u y) := by
  obtain ⟨V, K, U, hV, hxV, hVΩ, hK, _hKΩ, hU, hUs, hUd⟩ :=
    smooth_elliptic_local_derivative_family A hA hlam (m + q + 2)
      hΩ hell p hp f g hg hfg he hx
  obtain ⟨u, hu, hueq⟩ := OAI.Analysis.Normed.Function.Sobolev.exists_contDiff_pi_representative_of_compact_L2_derivatives
    (show 0 < m + 1 by omega) (show (m + 1) + q < m + q + 2 by omega) U hK hUs hUd
  refine ⟨V, u, hV, hxV, hVΩ, hu, ?_⟩
  filter_upwards [hU, hueq] with y hy hyeq
  intro hyV
  exact (hy hyV).symm.trans hyeq

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_LocalSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Local H¹ representatives, including representatives coming from overlapping
periodic cells, determine one smooth classical solution on the entire interior. -/
theorem smooth_classical_representative_of_local_weak_solution
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (w g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hlocal : ∀ x ∈ Ω, ∃ (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (p : H1Pair m)
      (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ p ∈ H1Zero univ ∧
      (∀ᵐ y ∂volume, y ∈ U → p.1 y = w y) ∧
      (∀ᵐ y ∂volume, y ∈ U → f y = g y) ∧
      WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = w y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x) := by
  have hreps (q : ℕ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Ω) :
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → w y = v y) := by
    obtain ⟨U, p, f, hU, hxU, hUΩ, hp, hpw, hfg, he⟩ := hlocal x hx
    obtain ⟨V, v, hV, hxV, hVU, hv, hpv⟩ := smooth_elliptic_contDiff_local_representative
      q A hA hlam hU (fun y hy z ↦ hell y (hUΩ hy) z) p hp f g hg hfg he hxU
    refine ⟨V, v, hV, hxV, hVU.trans hUΩ, hv, ?_⟩
    filter_upwards [hpw, hpv] with y hy hz
    intro hys
    exact (hy (hVU hys)).symm.trans (hz hys)
  obtain ⟨u, hu, hue⟩ := exists_smoothOn_representative hΩ w hreps
  refine ⟨u, hu, hue, ?_⟩
  intro x hx
  obtain ⟨U, p, f, hU, hxU, hUΩ, hp, hpw, hfg, he⟩ := hlocal x hx
  obtain ⟨V, v, hV, hxV, hVU, hv, hpv⟩ := smooth_elliptic_contDiff_local_representative
    2 A hA hlam hU (fun y hy z ↦ hell y (hUΩ hy) z) p hp f g hg hfg he hxU
  have hfgV : ∀ᵐ y ∂volume, y ∈ V → f y = g y :=
    hfg.mono fun y hy hys ↦ hy (hVU hys)
  have heV : WeakDivergenceEquation V (fun y ↦ A y (p.2 y)) f :=
    OAI.Analysis.PDE.Variational.weakEquation_congr_on he hVU (Eventually.of_forall fun _ _ ↦ rfl)
      (Eventually.of_forall fun _ _ ↦ rfl)
  have hvPDE := classical_equation_of_H1_representative hV A (hA.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    p hp f g hg.continuous hfgV heV v hv hpv
  have heq : EqOn u v V := by
    apply continuous_eqOn_of_local_ae hV
      (hu.continuousOn.mono (hVU.trans hUΩ)) hv.continuous.continuousOn
    filter_upwards [hue, hpw, hpv] with y hy hz ht
    intro hys
    exact (hy (hUΩ (hVU hys))).trans ((hz (hVU hys)).symm.trans (ht hys))
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  rw [classical_elliptic_operator_congr A hevent]
  exact hvPDE.2 x hxV

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_PeriodicClassical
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

/-- The actual periodic variational solution has a smooth classical interior
representative. The local argument includes all fundamental-cell seams. -/
theorem periodic_weak_solution_classical_representative
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m + 1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b - a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  apply smooth_classical_representative_of_local_weak_solution A hA hlam hopen hell
    (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u)) g hg
  intro x hx
  obtain ⟨U, q, F, hU, hxU, hUΩ, hq, heq, hqe⟩ := OAI.Analysis.PDE.Variational.periodicRepresentative_local_H1_equation
    J a b hab hL Ω hopen htrans hΩ k hk hface u A f hweak x hx
  refine ⟨U, q, F, hU, hxU, hUΩ, hq, ?_, ?_, heq⟩
  · exact hqe.mono fun y hy hys ↦ (hy hys).1
  · filter_upwards [hqe, hfg] with y hy hz
    intro hys
    exact (hy hys).2.2.trans (hz (hUΩ hys))

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_Periodicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem coordinatePeriodShift_mem_of_backward_invariant
    (J : Finset (Fin (m + 1))) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z ∈ Ω → x ∈ Ω) :
    ∀ z x, x ∈ Ω → x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z ∈ Ω := by
  intro z x hx
  apply hΩ (-z) (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z)
  simpa only [map_neg, add_neg_cancel_right] using hx

theorem continuous_representative_translation
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousOn u Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = w x)
    (c : OAI.Analysis.PDE.Variational.CellCoordinates m) (hc : ∀ x ∈ Ω, x + c ∈ Ω)
    (hw : ∀ x, w (x + c) = w x) : ∀ x ∈ Ω, u (x + c) = u x := by
  have hu' : ContinuousOn (fun x ↦ u (x + c)) Ω :=
    hu.comp (continuous_id.add_const c).continuousOn hc
  apply continuous_eqOn_of_local_ae hΩ hu' hu
  have heq' := (measurePreserving_add_right (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) c).quasiMeasurePreserving.ae heq
  filter_upwards [heq, heq'] with x hx hy
  intro hxs
  rw [hy (hc x hxs), hx hxs, hw x]

theorem continuous_periodic_value_representative
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ J, a i < b i)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hshift : ∀ z x, x ∈ Ω → x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContinuousOn u Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = OAI.Analysis.PDE.Variational.periodicRepresentative J a b f x) :
    ∀ (z : J → ℤ) x, x ∈ Ω → u (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z) = u x := by
  intro z
  exact continuous_representative_translation hΩ hu heq _ (hshift z)
    (OAI.Analysis.PDE.Variational.periodicRepresentative_periodic J a b hL f z)

/-- The classical representative of the actual periodic variational solution is
exactly periodic, not merely periodic almost everywhere. -/
theorem periodic_weak_solution_smooth_periodic
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m + 1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b - a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) ∧
      (∀ (z : J → ℤ) x, x ∈ Ω → v (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z) = v x) := by
  obtain ⟨v, hv, heq, hpde⟩ := periodic_weak_solution_classical_representative
    J a b hab hL Ω hopen htrans hΩ k hk hface u A hA hlam hell f hweak g hg hfg
  refine ⟨v, hv, heq, hpde, ?_⟩
  exact continuous_periodic_value_representative J a b hL hopen
    (coordinatePeriodShift_mem_of_backward_invariant J (b - a) hΩ)
    (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) v hv.continuousOn heq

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

theorem closedDirichletValue_local_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {q : ℕ}
    (w v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hv : ContDiffOn ℝ q v Ω)
    (hvw : ∀ᵐx, x ∈ Ω → v x = w x)
    (hbd : ∀x ∈ closure Ω \ Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        (∀ᵐy, y ∈ Ω ∩ U → g y = w y) ∧ (∀y ∈ (closure Ω \ Ω) ∩ U, g y = 0)) :
    ∀x ∈ closure Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        ∀y ∈ closure Ω ∩ U, g y = closedDirichletValue Ω v y := by
  intro x hx
  by_cases hxin : x ∈ Ω
  · refine ⟨Ω,hΩ,hxin,v,hv,?_⟩
    intro y hy
    simp [closedDirichletValue,hy.2]
  · obtain ⟨U,hU,hxU,g,hg,hgw,hgz⟩ := hbd x ⟨hx,hxin⟩
    have heq : EqOn g v (Ω ∩ U) := by
      apply continuous_eqOn_of_local_ae (hΩ.inter hU)
        (hg.continuousOn.mono inter_subset_right) (hv.continuousOn.mono inter_subset_left)
      filter_upwards [hvw,hgw] with y hyv hyg
      intro hy
      exact (hyg hy).trans (hyv hy.1).symm
    refine ⟨U,hU,hxU,g,hg,?_⟩
    intro y hy
    by_cases hyin : y ∈ Ω
    · simpa [closedDirichletValue,hyin] using heq ⟨hyin,hy.2⟩
    · simp [closedDirichletValue,hyin,hgz y ⟨⟨hy.1,hyin⟩,hy.2⟩]

theorem add_mem_of_backward_invariant {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x + L z ∈ Ω → x ∈ Ω) :
    ∀z x, x ∈ Ω → x + L z ∈ Ω := by
  intro z x hx
  apply hΩ (-z) (x + L z)
  simpa only [map_neg,add_neg_cancel_right] using hx

theorem closure_add_mem_of_invariant {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x ∈ Ω → x + L z ∈ Ω) :
    ∀x ∈ closure Ω, ∀z, x + L z ∈ closure Ω := by
  intro x hx z
  have hs : Ω ⊆ (fun y ↦ y + L z) ⁻¹' closure Ω :=
    fun y hy ↦ subset_closure (hΩ z y hy)
  exact closure_minimal hs (isClosed_closure.preimage (continuous_id.add_const _)) hx

theorem closedDirichletValue_periodic {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x + L z ∈ Ω → x ∈ Ω)
    {v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hv : ∀z x, x ∈ Ω → v (x + L z) = v x) :
    ∀x z, closedDirichletValue Ω v (x + L z) = closedDirichletValue Ω v x := by
  intro x z
  by_cases hx : x ∈ Ω
  · simp [closedDirichletValue,hx,add_mem_of_backward_invariant L hΩ z x hx,hv z x hx]
  · have hz : x + L z ∉ Ω := fun h ↦ hx (hΩ z x h)
    simp [closedDirichletValue,hx,hz]

/-- Honest local-to-global boundary regularity. Boundary representatives
are explicit inputs here; no trace or regularity theorem is assumed inside
the statement. Their almost-everywhere identities are upgraded on overlaps. -/
theorem global_periodic_dirichlet_representative
    {T : Type*} [AddCommGroup T] (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {Ω C : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) (hC : IsCompact C)
    (hΩper : ∀z x, x + L z ∈ Ω → x ∈ Ω)
    (hcover : ∀x ∈ closure Ω, ∃z, x + L z ∈ C)
    (q : ℕ) (w v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hv : ContDiffOn ℝ q v Ω)
    (hvw : ∀ᵐx, x ∈ Ω → v x = w x)
    (hvper : ∀z x, x ∈ Ω → v (x + L z) = v x)
    (hbd : ∀x ∈ closure Ω \ Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        (∀ᵐy, y ∈ Ω ∩ U → g y = w y) ∧ (∀y ∈ (closure Ω \ Ω) ∩ U, g y = 0)) :
    ∃f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q f ∧ (∀x z, f (x + L z) = f x) ∧
      EqOn f v Ω ∧ (∀x ∈ closure Ω \ Ω, f x = 0) ∧
      (∀ᵐx, x ∈ Ω → f x = w x) := by
  obtain ⟨f,hf,hfp,hfe⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_periodic_contDiff_extension_of_local_on L hL
    isClosed_closure hC (closure_add_mem_of_invariant L (add_mem_of_backward_invariant L hΩper))
    hcover q (closedDirichletValue Ω v)
    (fun x _ z ↦ closedDirichletValue_periodic L hΩper hvper x z)
    (closedDirichletValue_local_representatives hΩ w v hv hvw hbd)
  have he : EqOn f v Ω := fun x hx ↦ by
    simpa [closedDirichletValue,hx] using hfe x (subset_closure hx)
  refine ⟨f,hf,hfp,he,?_,?_⟩
  · intro x hx
    simpa [closedDirichletValue,hx.2] using hfe x hx.1
  · filter_upwards [hvw] with x hx
    intro hxin
    exact (he hxin).trans (hx hxin)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_GlobalBoundaryCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem closure_transverse_bounds
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ closure Ω) :
    ∀ i, i ∉ J → a i ≤ x i ∧ x i ≤ b i := by
  intro i hi
  constructor
  · exact closure_minimal (fun y hy ↦ (htrans hy i hi).1.le)
      (isClosed_le continuous_const (continuous_apply i)) hx
  · exact closure_minimal (fun y hy ↦ (htrans hy i hi).2.le)
      (isClosed_le (continuous_apply i) continuous_const) hx

theorem coordinateWrap_mem_closed_cell
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : ∀ i, i ∉ J → a i ≤ x i ∧ x i ≤ b i) :
    OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x ∈ Icc a b := by
  have hbnd (i : Fin (m+1)) :
      a i ≤ OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x i ∧ OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x i ≤ b i := by
    by_cases hi : i ∈ J
    · have hpos : 0 < b i-a i := sub_pos.mpr (hL i hi)
      have hlo := (le_div_iff₀ hpos).mp (Int.floor_le ((x i-a i)/(b i-a i)))
      have hhi := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one ((x i-a i)/(b i-a i)))
      simp only [OAI.Analysis.PDE.Variational.coordinateWrap,ite_eq_left hi,Pi.sub_apply]
      constructor <;> nlinarith
    · simpa only [OAI.Analysis.PDE.Variational.coordinateWrap,ite_eq_right hi] using hx i hi
  exact ⟨fun i ↦ (hbnd i).1, fun i ↦ (hbnd i).2⟩

/-- The actual transverse-bounded periodic geometry has a compact set of
representatives, including every boundary point and every cell seam. -/
theorem closed_domain_has_cell_representatives
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b) :
    ∀ x ∈ closure Ω, ∃ z : J → ℤ, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Icc a b := by
  intro x hx
  refine ⟨fun i ↦ -⌊(x i-a i)/(b i-a i)⌋,?_⟩
  have hw := coordinateWrap_mem_closed_cell J a b hL (closure_transverse_bounds J a b htrans hx)
  rw [OAI.Analysis.PDE.Variational.coordinateWrap_eq_add_shift] at hw
  simpa only [Pi.sub_apply] using hw

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_PeriodicDirichletSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Global finite-order smooth representative of the genuine periodic weak
Dirichlet solution. Only the local boundary regularity is left as an explicit
input; all overlap, extension, periodicity, and classical equation conclusions
are proved here. -/
theorem periodic_weak_solution_global_smooth_dirichlet
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    (q : ℕ)
    (hbd : ∀ x ∈ closure Ω \ Ω, ∃ U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q v U ∧
        (∀ᵐ y, y ∈ Ω ∩ U → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
        (∀ y ∈ (closure Ω \ Ω) ∩ U, v y = 0)) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q v ∧
      (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
      (∀ᵐ y, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ closure Ω \ Ω, v x = 0) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  obtain ⟨v,hv,hve,hvpde,hvper⟩ := periodic_weak_solution_smooth_periodic
    J a b hab hL Ω hopen htrans hΩ k hk hface u A hA hlam hell f hweak g hg hfg
  obtain ⟨w,hw,hwp,hwe,hwz,hwae⟩ := global_periodic_dirichlet_representative
    (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a))
    (OAI.Analysis.PDE.Variational.finite_coordinatePeriodShift_norm J (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)))
    hopen (isCompact_Icc) hΩ (closed_domain_has_cell_representatives J a b hL htrans)
    q (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u)) v
    (hv.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hve hvper hbd
  refine ⟨w,hw,fun z x ↦ hwp x z,hwae,hwz,?_⟩
  intro x hx
  have he : w =ᶠ[𝓝 x] v := Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy ↦ hwe hy
  rw [classical_elliptic_operator_congr A he]
  exact hvpde x hx

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_PeriodicDirichletWeakExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

theorem periodic_coefficient_bounded_on_domain
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x) :
    ∃ M : ℝ, ∀ x ∈ Ω, ‖A x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨M,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := closed_domain_has_cell_representatives J a b hL htrans x (subset_closure hx)
  simpa only [hAp] using hM (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) hz

theorem identityExtendCoefficient_periodic
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x) :
    ∀ z x, OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) =
      OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A x := by
  intro z x
  by_cases hx : x ∈ Ω
  · have hz := add_mem_of_backward_invariant (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a)) hΩ z x hx
    simp only [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hx,OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hz,hAp]
  · have hz : x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∉ Ω := fun h ↦ hx (hΩ z x h)
    simp only [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_not_mem Ω A hx,OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_not_mem Ω A hz]

/-- Actual periodic weak existence only assumes coercivity inside the physical
domain. Boundedness follows from periodicity and the compact reference cell;
the coefficient is extended by the identity solely for the variational solve. -/
theorem exists_periodic_weak_solution_of_domain_ellipticity
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : Continuous A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)),
      WeakDivergenceEquation Ω
        (fun x ↦ A x (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val x)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f) ∧
      min lam 1*‖u‖ ≤ (2*(b k-a k))*‖f‖ := by
  obtain ⟨M,hM⟩ := periodic_coefficient_bounded_on_domain J a b hL htrans A hA hAp
  have hmeas : AEStronglyMeasurable (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A) volume :=
    OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_measurable Ω hopen.measurableSet A hA.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ x ∂volume, ‖OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A x‖ ≤ max M 1 :=
    OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_bound Ω A (Eventually.of_forall hM)
  have hell' : ∀ᵐ x ∂volume, x ∈ Ω → ∀ z : OAI.Analysis.PDE.Variational.CellVectors m,
      lam*‖z‖^2 ≤ inner ℝ z (A x z) := by
    exact Eventually.of_forall fun x hx z ↦ by simpa only [real_inner_comm] using hell x hx z
  obtain ⟨u,hu,hue⟩ := OAI.Analysis.PDE.Variational.exists_global_periodic_weak_solution J a b hab hL Ω hopen htrans hΩ
    k hface (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A) hmeas
    (show 0 ≤ max M 1 from le_trans zero_le_one (le_max_right _ _)) hbound
    (lt_min hlam zero_lt_one) (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_elliptic Ω A hell')
    (identityExtendCoefficient_periodic J a b hΩ A hAp) f
  refine ⟨u,?_,hue⟩
  apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hu Subset.rfl
  · exact Eventually.of_forall fun x hx ↦ by rw [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hx]
  · exact Eventually.of_forall fun _ _ ↦ rfl

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_PeriodicDirichletClassicalExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Actual global periodic classical Dirichlet solvability on a regular
periodic sublevel domain. The proof constructs the weak solution, proves its
interior and boundary regularity, and glues its jets to a globally smooth
periodic representative. No inverse or regularity hypothesis is assumed. -/
theorem exists_global_periodic_classical_dirichlet_solution
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ V, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : closure {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : closure {x | r x < 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : OAI.Analysis.PDE.Variational.PeriodicH10 a b {x | r x < 0} (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)),
      ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ,
        min lam 1*‖u‖ ≤ (2*(b k-a k))*‖f‖ ∧
        ContDiff ℝ q v ∧
        (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
        (∀ᵐ y, r y < 0 → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b
          (OAI.Analysis.PDE.Variational.periodicValue a b {x | r x < 0} _ u) y) ∧
        (∀ x ∈ closure {y | r y < 0} \ {y | r y < 0}, v x = 0) ∧
        (∀ x, r x < 0 → -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  have hopen : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have htrans' : {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b := subset_closure.trans htrans
  have hell' : ∀ x ∈ {x | r x < 0}, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z :=
    fun x hx ↦ hell x (hcoeff (subset_closure hx))
  have hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      k.insertNth (b k) y ∉ {x | r x < 0} := by
    intro y _ hy
    have hlt := (htrans' hy k hk).2
    simp at hlt
  obtain ⟨u,hu,hue⟩ := exists_periodic_weak_solution_of_domain_ellipticity J a b hab hL
    {x | r x < 0} hopen htrans' hΩ k hface A hA.continuous hlam hell' hAp f
  have hbd := periodic_weak_solution_boundary_representative J a b hab hL r hr hΩ k hk
    hface u A hA f g hg hfg hu hV hlam hell hreg htrans hcoeff q hq
  obtain ⟨v,hv,hvp,hve,hvz,hvpde⟩ := periodic_weak_solution_global_smooth_dirichlet
    J a b hab hL {x | r x < 0} hopen htrans' hΩ k hk hface u A hA hlam hell' f hu g hg hfg q
    (fun x hx ↦ by
      obtain ⟨O,w,hO,hxO,hw,hwe,hwz⟩ := hbd x hx
      exact ⟨O,hO,hxO,w,hw.contDiffOn,hwe,hwz⟩)
  exact ⟨u,v,hue,hv,hvp,hve,hvz,hvpde⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_PeriodicDirichletData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem periodic_ae_eq_of_cell
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i)
    {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hfp : ∀ z x, f (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = f x)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x)
    (he : f =ᵐ[volume.restrict (Icc a b)] g) :
    ∀ᵐ x, x ∈ OAI.Analysis.PDE.Variational.transverseBox J a b → f x = g x := by
  have he' : ∀ᵐ x ∂volume, x ∈ Icc a b → f x = g x :=
    (ae_restrict_iff' measurableSet_Icc).mp he
  have hall : ∀ᵐ x ∂volume, ∀ z : J → ℤ,
      x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Icc a b →
      f (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) := by
    apply ae_all_iff.mpr
    intro z
    exact (measurePreserving_add_right volume (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)).quasiMeasurePreserving.ae he'
  filter_upwards [hall] with x hx
  intro hxt
  obtain ⟨z,hz⟩ := OAI.Analysis.PDE.Variational.exists_translate_in_cell J a b hL x hxt
  simpa only [hfp,hgp] using hx z hz

theorem periodicRepresentative_cellToL2_ae
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i)
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x) :
    ∀ᵐ x, x ∈ OAI.Analysis.PDE.Variational.transverseBox J a b →
      OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.cellToL2 a b g hg) x = g x := by
  apply periodic_ae_eq_of_cell J a b hL
    (OAI.Analysis.PDE.Variational.periodicRepresentative_periodic J a b hL _) hgp
  filter_upwards [OAI.Analysis.PDE.Variational.coordinateWrap_ae_eq_self J a b hL,
    (OAI.Analysis.PDE.Variational.memLp_continuous_cell a b hg).coeFn_toLp] with x hx hy
  simpa only [OAI.Analysis.PDE.Variational.periodicRepresentative,Function.comp_apply,hx,id_eq,OAI.Analysis.PDE.Variational.cellToL2] using hy

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_PeriodicDirichletSublevel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Smooth periodic forcing produces an actual global smooth periodic
zero-Dirichlet solution. All L² representatives and boundary regularity
are constructed in the proof. -/
theorem exists_smooth_periodic_dirichlet_solution
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ V, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : {x | r x ≤ 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : {x | r x ≤ 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q v ∧
      (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
      (∀ x, r x = 0 → v x = 0) ∧
      (∀ x, r x < 0 → -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  have hcl := closure_strict_sublevel_of_regular r (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hreg
  have hfg : ∀ᵐ y, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.cellToL2 a b g hg.continuous) y = g y := by
    filter_upwards [periodicRepresentative_cellToL2_ae J a b hL g hg.continuous hgp] with y hy
    intro hyr
    apply hy
    intro i hi
    exact ⟨(htrans hyr.le i hi).1.le,(htrans hyr.le i hi).2.le⟩
  obtain ⟨u,v,_,hv,hvp,_,hvz,hve⟩ := exists_global_periodic_classical_dirichlet_solution
    J a b hab hL r hr hΩ k hk A hA hAp (OAI.Analysis.PDE.Variational.cellToL2 a b g hg.continuous) g hg hfg
    hV hlam hell hreg (by rwa [hcl]) (by rwa [hcl]) q hq
  refine ⟨v,hv,hvp,?_,hve⟩
  intro x hx
  apply hvz x
  rw [hcl]
  exact ⟨hx.le,by simp [hx]⟩

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SmoothMooreSolver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion

variable {m n : ℕ} {P V ι κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ] [Nonempty κ]

omit [FiniteDimensional ℝ P] in
/-- A genuine smooth solution of the physical Moore linearization on an
arbitrary periodic lattice domain. The weak equation is constructed in
adapted coordinates and then transported back, including the flux and
gradient transformations. -/
theorem exists_smooth_moore_dirichlet_solution_of_elliptic
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (hA : ContDiff ℝ ∞ (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))))
    {U : Set (CoordinateSpace n 4)} (hU : IsOpen U)
    (hDU : {x | r x ≤ 0} ⊆ U) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ U, ∀ z : CoordinateSpace n 4, lam * ‖z‖ ^ 2 ≤
      inner ℝ (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) z) z)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x) := by
  let T := latticeCellEquiv e lat c d
  let L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4 := (rawCellEuclidean m).symm.trans T
  have hLT : cellPhysicalEquiv L = T := by
    apply ContinuousLinearEquiv.ext
    funext x
    change T ((rawCellEuclidean m).symm (rawCellEuclidean m x)) = T x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let A := fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
    (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))
  have hAp : LatticePeriodic e lat A :=
    ((hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix).comp
      (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ))
  obtain ⟨R, hR, htrans⟩ := exists_latticeCell_transverse_bound e lat c d hC hbounded
  let a := latticeCellLower d R
  let b := latticeCellUpper d R
  let J := latticeCellIndices d
  have hlen : ∀ i ∈ J, (b - a) i = 1 := latticeCell_period_length d R
  have hrT : ∀ z x, r (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)) = r (T x) :=
    hrp.comp_latticeCellEquiv c d (b-a) hlen
  have hAT : ∀ z x, rawCellCoefficient L A (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) =
      rawCellCoefficient L A x := by
    intro z x
    have ha := hAp.comp_latticeCellEquiv c d (b-a) hlen z x
    change L.symm.toContinuousLinearMap.comp
        ((A (cellPhysicalEquiv L (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z))).comp
          L.symm.toContinuousLinearMap.adjoint) =
      L.symm.toContinuousLinearMap.comp
        ((A (cellPhysicalEquiv L x)).comp L.symm.toContinuousLinearMap.adjoint)
    rw [hLT]
    exact congrArg (fun B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 ↦ L.symm.toContinuousLinearMap.comp
      (B.comp L.symm.toContinuousLinearMap.adjoint)) ha
  have hgT : ∀ z x, -(g (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z))) = -(g (T x)) := by
    intro z x
    rw [hgp.comp_latticeCellEquiv c d (b-a) hlen]
  have hregT : ∀ x, (r ∘ T) x = 0 → fderiv ℝ (r ∘ T) x ≠ 0 := by
    intro x hx hz
    have hder : fderiv ℝ (r ∘ T) x = (fderiv ℝ r (T x)).comp T.toContinuousLinearMap := by
      rw [fderiv_comp x (hr.differentiable (by simp) _) T.differentiableAt, T.fderiv]
    apply hreg (T x) hx
    ext y
    have hy := congrArg (fun B : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ B (T.symm y)) hz
    rw [hder] at hy
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, zero_apply] using hy
  have hellT : ∀ x ∈ T ⁻¹' U, ∀ z : OAI.Analysis.PDE.Variational.CellVectors m,
      (lam / (‖L.toContinuousLinearMap‖ + 1)^2) * ‖z‖^2 ≤
        inner ℝ (rawCellCoefficient L A x z) z := by
    intro x hx z
    apply rawCellCoefficient_elliptic L A hlam.le
    simpa only [hLT] using hell (T x) hx
  have hlamT : 0 < lam / (‖L.toContinuousLinearMap‖ + 1)^2 := by positivity
  let k : Fin (m + 1) := d.symm (Sum.inr (Classical.choice (inferInstance : Nonempty κ)))
  have hk : k ∉ J := inr_not_mem_latticeCellIndices d _
  obtain ⟨v, hv, hvp, hvz, hve⟩ := OAI.Analysis.PDE.Weak.exists_smooth_periodic_dirichlet_solution J a b
    (latticeCellLower_le_upper d hR) (latticeCell_period_pos d R)
    (r ∘ T) (hr.comp T.contDiff) (fun z x hx ↦ by
      change r (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)) < 0 at hx
      rwa [hrT z x] at hx)
    k hk (rawCellCoefficient L A) (contDiff_rawCellCoefficient L hA) hAT
    (fun x ↦ -(g (T x))) (hg.comp T.contDiff).neg hgT
    (hU.preimage T.continuous) hlamT hellT hregT htrans
    (fun x hx ↦ hDU hx) q hq
  refine ⟨v ∘ T.symm, hv.comp T.symm.contDiff,
    latticePeriodic_of_coordinate_periodic e lat c d (b-a) hlen hvp, ?_, ?_⟩
  · intro x hx
    apply hvz
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
  · intro x hx
    have hxT : (r ∘ T) (T.symm x) < 0 := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
    have he := hve (T.symm x) hxT
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he
    have h := moore_linearization_of_rawCell_equation L (hψ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (hv.of_le (by exact_mod_cast hq)) he
    simpa only [hLT, ContinuousLinearEquiv.apply_symm_apply] using h

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SmoothMooreExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]

omit [FiniteDimensional ℝ P] in
/-- Smooth-data solvability for the actual Moore linearization on a
periodic domain. The coordinate chart, compact transverse box, coefficient
regularity, ellipticity neighborhood, and variational solution are all
constructed. No inverse or linear solvability hypothesis is assumed. -/
theorem exists_smooth_moore_dirichlet_solution_oai
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x) := by
  classical
  let N := finrank ℝ V
  have hN : 0 < N := Module.finrank_pos (R := ℝ) (M := V)
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let c : Basis (Fin N) ℝ V := Module.finBasis ℝ V
  let m := Fintype.card ι + N - 1
  have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (ι ⊕ Fin N) := by
    simp only [Fintype.card_fin, Fintype.card_sum]
    dsimp [m]
    omega
  let d : Fin (m + 1) ≃ ι ⊕ Fin N := Fintype.equivOfCardEq hcard
  obtain ⟨U, lam, hU, hDU, hlam, hell⟩ :=
    smooth_mooreCoefficient_elliptic_neighborhood hn e lat hC hr.continuous hrp hbounded
      hψ hψp hpos
  apply exists_smooth_moore_dirichlet_solution_of_elliptic e lat c d hC
    hr hrp hbounded hreg hψ hψp hg hgp (contDiff_smooth_mooreCoefficient hψ)
    hU hDU hlam ?_ q hq
  intro x hx z
  simpa only [real_inner_comm] using hell x hx z

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Dirichlet.exists_smooth_moore_dirichlet_solution_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Dirichlet.exists_smooth_moore_dirichlet_solution_oai.{u_1, u_2, u_3}
