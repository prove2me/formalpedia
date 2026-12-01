-- Prove2me | Definitions.hex_98.hex_ca.Def_OAIQ534HG009
-- name    : OAIQ534HG009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:57:41.277372+00:00
-- url     : https://prove2.me/theorems/98ca4707-2b97-54cf-946d-bbe6f5650c27
-- title:
--   Definitions bundle OAIQ534HG009 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 445 declarations of OpenAI's Lean: 124 definitions, 2 inductive types or structures, 19 instances and 300 theorems. The definitions and types are `OAI.HarmonicCounterexample.Angular.angularOperator`, `OAI.HarmonicCounterexample.Angular.coordinates`, `OAI.HarmonicCounterexample.Angular.coreEvaluation`, `OAI.HarmonicCounterexample.Angular.coreRestriction`, `OAI.HarmonicCounterexample.Angular.evaluate`, `OAI.HarmonicCounterexample.Angular.factorialWeight`, `OAI.HarmonicCounterexample.Angular.fischer`, `OAI.HarmonicCounterexample.Angular.fischerCore`, `OAI.HarmonicCounterexample.Angular.plane`, `OAI.HarmonicCounterexample.Angular.planeMatrix`, `OAI.HarmonicCounterexample.Angular.planePair`, `OAI.HarmonicCounterexample.Angular.polynomialRotation`, `OAI.HarmonicCounterexample.Angular.regularHarmonic`, `OAI.HarmonicCounterexample.Angular.regularValue`, `OAI.HarmonicCounterexample.Angular.rotation`, `OAI.HarmonicCounterexample.Angular.rotationCLM`, `OAI.HarmonicCounterexample.Angular.roundEigenvalue`, `OAI.HarmonicCounterexample.AngularStream.globalSlot`, `OAI.HarmonicCounterexample.AngularStream.pulseIndex`, `OAI.HarmonicCounterexample.AngularStream.scalar`, `OAI.HarmonicCounterexample.AngularStream.scalarShape`, `OAI.HarmonicCounterexample.Berger.connectionCoeff`, `OAI.HarmonicCounterexample.Berger.connectionMatrix`, `OAI.HarmonicCounterexample.Berger.euclideanLaplacian`, `OAI.HarmonicCounterexample.Berger.euler`, `OAI.HarmonicCounterexample.Berger.gradient`, `OAI.HarmonicCounterexample.Berger.hessian`, `OAI.HarmonicCounterexample.Berger.hopfDerivative`, `OAI.HarmonicCounterexample.Berger.horizontalFactor`, `OAI.HarmonicCounterexample.Berger.horizontalRicciNumerator`, `OAI.HarmonicCounterexample.Berger.lowerConnectionCoeff`, `OAI.HarmonicCounterexample.Berger.normalAlpha`, `OAI.HarmonicCounterexample.Berger.normalAlphaD`, `OAI.HarmonicCounterexample.Berger.normalBeta`, `OAI.HarmonicCounterexample.Berger.normalBetaD`, `OAI.HarmonicCounterexample.Berger.normalDelta`, `OAI.HarmonicCounterexample.Berger.normalDeltaD`, `OAI.HarmonicCounterexample.Berger.normalEpsilon`, `OAI.HarmonicCounterexample.Berger.normalEpsilonD`, `OAI.HarmonicCounterexample.Berger.normalGamma` and 86 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: `HarmonicGrowth_Angular`, `HarmonicGrowth_AngularTrace`, `HarmonicGrowth_Berger`, `HarmonicGrowth_Counting`, `HarmonicGrowth_Curvature`, `HarmonicGrowth_Cycling`, `HarmonicGrowth_Growth`, `HarmonicGrowth_HopfSpectrum`, `HarmonicGrowth_Intrinsic`, `HarmonicGrowth_Main`, `HarmonicGrowth_PolarGeometry`, `HarmonicGrowth_PolynomialControl`, `HarmonicGrowth_Profiles`, `HarmonicGrowth_Realization`, `HarmonicGrowth_SpectralSelection`, `HarmonicGrowth_StreamData`.
--
--   **Imports.** It imports the published bundle `Def_HarmonicDimensionComparison`; the bundle `OAIQ534HG008` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ534HG011`; the statements `OAI_HarmonicCounterexample_LinearODE_actual_physical_endpoint_C1`, `OAI_HarmonicCounterexample_LinearODE_local_physical_tuning` and `OAI_HarmonicCounterexample_LinearODE_selected_finite_berger_word_estimates`; the proofs of `OAI_HarmonicCounterexample_LinearODE_actual_physical_endpoint_C1`, `OAI_HarmonicCounterexample_LinearODE_local_physical_tuning` and `OAI_HarmonicCounterexample_LinearODE_selected_finite_berger_word_estimates`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_5d.hex_aa.Def_HarmonicDimensionComparison
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008

section
-- module Solutions.OAIQ534_HG.Compat
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Berger
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Berger

variable {ι : Type*} [Fintype ι]

lemma dot_self_nonneg (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

lemma dot_self_pos {w : ι → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
  lt_of_le_of_ne (dot_self_nonneg w) (Ne.symm (mt dotProduct_self_eq_zero.mp hw))

/-- Bessel's two-vector inequality, without an implicit Euclidean norm instance. -/
lemma two_vector_bessel {u v : ι → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (w : ι → ℝ) : (u ⬝ᵥ w)^2 + (v ⬝ᵥ w)^2 ≤ w ⬝ᵥ w := by
  have hvu : v ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have hwu : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm _ _
  have hwv : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm _ _
  have h := dot_self_nonneg (w - (u ⬝ᵥ w) • u - (v ⬝ᵥ w) • v)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    hu, hv, huv, hvu, hwu, hwv, smul_eq_mul] at h
  nlinarith

variable [DecidableEq ι]

/-- Cartesian coefficient tensor of dr²+r²G(a,q,J), with u=x/r,
v=Jx/r and c=a²q^(-1/m). The radial eigenvalue remains exactly one. -/
def tensor (u v : ι → ℝ) (c q : ℝ) : Matrix ι ι ℝ :=
  c • 1 + (1-c) • vecMulVec u u + (c*(q-1)) • vecMulVec v v

omit [Fintype ι] in
lemma tensor_symmetric (u v : ι → ℝ) (c q : ℝ) : (tensor u v c q).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [tensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, star_trivial]
  by_cases h : i = j
  · subst j
    ring
  · simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

lemma tensor_quadratic (u v w : ι → ℝ) (c q : ℝ) :
    w ⬝ᵥ (tensor u v c q *ᵥ w) =
      c * (w ⬝ᵥ w) + (1-c) * (u ⬝ᵥ w)^2 + c*(q-1)*(v ⬝ᵥ w)^2 := by
  simp only [tensor, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm w u, dotProduct_comm w v]
  ring

/-- Uniform ellipticity with the exact three eigenvalue bounds. -/
theorem tensor_lower_bound {u v : ι → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    {c q ell : ℝ} (hell1 : ell ≤ 1) (hellc : ell ≤ c) (hellcq : ell ≤ c*q)
    (w : ι → ℝ) : ell * (w ⬝ᵥ w) ≤ w ⬝ᵥ (tensor u v c q *ᵥ w) := by
  rw [tensor_quadratic]
  have hb := two_vector_bessel hu hv huv w
  have h₁ := mul_nonneg (sub_nonneg.2 hell1) (sq_nonneg (u ⬝ᵥ w))
  have h₂ := mul_nonneg (sub_nonneg.2 hellcq) (sq_nonneg (v ⬝ᵥ w))
  have h₃ := mul_nonneg (sub_nonneg.2 hellc)
    (show 0 ≤ w ⬝ᵥ w - (u ⬝ᵥ w)^2 - (v ⬝ᵥ w)^2 by linarith)
  nlinarith

/-- Actual positive definiteness of the Berger radial extension, including
q<1 on the negative-amplitude control pulses. -/
theorem tensor_posDef {u v : ι → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) : (tensor u v c q).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (tensor_symmetric _ _ _ _)
  intro w hw
  simp only [star_trivial]
  let ell := min 1 (min c (c*q))
  have hell : 0 < ell := lt_min (by norm_num) (lt_min hc (mul_pos hc hq))
  have hb := tensor_lower_bound hu hv huv (min_le_left 1 (min c (c*q)))
    ((min_le_right 1 (min c (c*q))).trans (min_le_left c (c*q)))
    ((min_le_right 1 (min c (c*q))).trans (min_le_right c (c*q))) w
  exact lt_of_lt_of_le (mul_pos hell (dot_self_pos hw)) hb

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Berger

namespace ComplexStructure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma preserves_dot (J : ComplexStructure ι) (x y : ι → ℝ) :
    (J.matrix *ᵥ x) ⬝ᵥ (J.matrix *ᵥ y) = x ⬝ᵥ y := by
  calc
    (J.matrix *ᵥ x) ⬝ᵥ (J.matrix *ᵥ y) = x ⬝ᵥ (J.matrixᵀ *ᵥ (J.matrix *ᵥ y)) := by
      rw [dotProduct_mulVec x J.matrixᵀ (J.matrix *ᵥ y), vecMul_transpose]
    _ = x ⬝ᵥ y := by rw [mulVec_mulVec, J.orthogonal, one_mulVec]

lemma orthogonal_radial (J : ComplexStructure ι) (x : ι → ℝ) :
    x ⬝ᵥ (J.matrix *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (J.matrix *ᵥ x) = -(x ⬝ᵥ (J.matrix *ᵥ x)) := by
    calc
      x ⬝ᵥ (J.matrix *ᵥ x) = (J.matrixᵀ *ᵥ x) ⬝ᵥ x := by
        rw [dotProduct_mulVec, ← vecMul_transpose J.matrixᵀ x, transpose_transpose]
      _ = -(x ⬝ᵥ (J.matrix *ᵥ x)) := by
        rw [J.skew, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

end ComplexStructure
end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Cartesian

abbrev Coord (n : ℕ) := Fin n → ℝ

def squareRadius {n : ℕ} (x : Coord n) : ℝ := x ⬝ᵥ x

def radius {n : ℕ} (x : Coord n) : ℝ := Real.sqrt (squareRadius x)

def logRadius {n : ℕ} (x : Coord n) : ℝ := (1/2:ℝ) * Real.log (squareRadius x)

lemma squareRadius_nonneg {n : ℕ} (x : Coord n) : 0 ≤ squareRadius x := by
  unfold squareRadius dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

@[simp] lemma squareRadius_zero {n : ℕ} : squareRadius (0 : Coord n) = 0 := by
  simp [squareRadius]

@[simp] lemma squareRadius_eq_zero {n : ℕ} {x : Coord n} : squareRadius x = 0 ↔ x = 0 :=
  dotProduct_self_eq_zero

lemma squareRadius_pos {n : ℕ} {x : Coord n} (hx : x ≠ 0) : 0 < squareRadius x :=
  lt_of_le_of_ne (squareRadius_nonneg x) (Ne.symm (mt squareRadius_eq_zero.mp hx))

@[simp] lemma radius_zero {n : ℕ} : radius (0 : Coord n) = 0 := by simp [radius]

lemma radius_pos {n : ℕ} {x : Coord n} (hx : x ≠ 0) : 0 < radius x :=
  Real.sqrt_pos.2 (squareRadius_pos hx)

lemma radius_sq {n : ℕ} (x : Coord n) : radius x ^ 2 = squareRadius x :=
  Real.sq_sqrt (squareRadius_nonneg x)

lemma squareRadius_smooth {n : ℕ} : ContDiff ℝ ∞ (@squareRadius n) := by
  unfold squareRadius dotProduct
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

lemma radius_continuous {n : ℕ} : Continuous (@radius n) :=
  Real.continuous_sqrt.comp squareRadius_smooth.continuous

lemma radius_smoothAt {n : ℕ} {x : Coord n} (hx : x ≠ 0) : ContDiffAt ℝ ∞ radius x :=
  squareRadius_smooth.contDiffAt.sqrt (squareRadius_pos hx).ne'

lemma logRadius_smoothAt {n : ℕ} {x : Coord n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ logRadius x :=
  contDiffAt_const.mul (squareRadius_smooth.contDiffAt.log (squareRadius_pos hx).ne')

lemma logRadius_eq_log_radius {n : ℕ} (x : Coord n) :
    logRadius x = Real.log (radius x) := by
  unfold logRadius
  rw [← radius_sq x, Real.log_pow]
  ring

lemma radius_exp_bound {n : ℕ} {x : Coord n} {t : ℝ} (hx : x ≠ 0) :
    logRadius x < t ↔ radius x < Real.exp t := by
  rw [logRadius_eq_log_radius x, Real.log_lt_iff_lt_exp (radius_pos hx)]

end HarmonicCounterexample.Cartesian

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Cartesian
open Berger

/-- Unit radial vector in the background Cartesian metric. -/
def radialUnit {n : ℕ} (x : Coord n) : Coord n := (radius x)⁻¹ • x

/-- Unit Hopf vector for the indicated orthogonal complex structure. -/
def hopfUnit {n : ℕ} (J : ComplexStructure (Fin n)) (x : Coord n) : Coord n :=
  (radius x)⁻¹ • (J.matrix *ᵥ x)

lemma radialUnit_unit {n : ℕ} {x : Coord n} (hx : x ≠ 0) :
    radialUnit x ⬝ᵥ radialUnit x = 1 := by
  simp only [radialUnit, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  change (radius x)⁻¹ * ((radius x)⁻¹ * squareRadius x) = 1
  rw [← radius_sq x]
  have h := (radius_pos hx).ne'
  field_simp

lemma hopfUnit_unit {n : ℕ} (J : ComplexStructure (Fin n)) {x : Coord n} (hx : x ≠ 0) :
    hopfUnit J x ⬝ᵥ hopfUnit J x = 1 := by
  simp only [hopfUnit, smul_dotProduct, dotProduct_smul, smul_eq_mul, J.preserves_dot]
  change (radius x)⁻¹ * ((radius x)⁻¹ * squareRadius x) = 1
  rw [← radius_sq x]
  have h := (radius_pos hx).ne'
  field_simp

lemma radial_hopf_orthogonal {n : ℕ} (J : ComplexStructure (Fin n)) (x : Coord n) :
    radialUnit x ⬝ᵥ hopfUnit J x = 0 := by
  simp [radialUnit, hopfUnit, smul_dotProduct, dotProduct_smul, J.orthogonal_radial]

lemma radialUnit_smoothAt {n : ℕ} {x : Coord n} (hx : x ≠ 0) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => radialUnit y i) x := by
  exact ((radius_smoothAt hx).inv (radius_pos hx).ne').mul (contDiff_apply ℝ ℝ i).contDiffAt

lemma hopfUnit_smoothAt {n : ℕ} (J : ComplexStructure (Fin n))
    {x : Coord n} (hx : x ≠ 0) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => hopfUnit J y i) x := by
  apply ((radius_smoothAt hx).inv (radius_pos hx).ne').mul
  change ContDiffAt ℝ ∞ (fun y => ∑ j, J.matrix i j * y j) x
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.mul (contDiff_apply ℝ ℝ j).contDiffAt

/-- The actual punctured Cartesian tensor; J may switch on round gaps. -/
def rawCoefficient {n : ℕ} (c q : ℝ → ℝ) (J : ℝ → ComplexStructure (Fin n))
    (x : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  if x = 0 then 1 else
    tensor (radialUnit x) (hopfUnit (J (logRadius x)) x) (c (logRadius x)) (q (logRadius x))

lemma rawCoefficient_posDef {n : ℕ} (c q : ℝ → ℝ) (J : ℝ → ComplexStructure (Fin n))
    (hc : ∀ t, 0 < c t) (hq : ∀ t, 0 < q t) (x : Coord n) :
    (rawCoefficient c q J x).PosDef := by
  classical
  unfold rawCoefficient
  split_ifs with hx
  · exact Matrix.PosDef.one
  · exact tensor_posDef (radialUnit_unit hx) (hopfUnit_unit _ hx)
      (radial_hopf_orthogonal _ _) (hc _) (hq _)

lemma fixedTensor_smoothAt {n : ℕ} (c q : ℝ → ℝ) (J : ComplexStructure (Fin n))
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q) {x : Coord n} (hx : x ≠ 0)
    (i j : Fin n) : ContDiffAt ℝ ∞
      (fun y => tensor (radialUnit y) (hopfUnit J y) (c (logRadius y)) (q (logRadius y)) i j) x := by
  have hlog := logRadius_smoothAt hx
  have hc' := hc.contDiffAt.comp x hlog
  have hq' := hq.contDiffAt.comp x hlog
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · exact hc'.mul contDiffAt_const
    · exact (contDiffAt_const.sub hc').mul ((radialUnit_smoothAt hx i).mul (radialUnit_smoothAt hx j))
  · exact (hc'.mul (hq'.sub contDiffAt_const)).mul
      ((hopfUnit_smoothAt J hx i).mul (hopfUnit_smoothAt J hx j))

lemma rawCoefficient_smoothAt_nonzero {n : ℕ} (c q : ℝ → ℝ)
    (J : ℝ → ComplexStructure (Fin n))
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (hJ : ∀ t, (∀ᶠ s in 𝓝 t, J s = J t) ∨ (∀ᶠ s in 𝓝 t, q s = 1))
    {x : Coord n} (hx : x ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => rawCoefficient c q J y i j) x := by
  have hf := fixedTensor_smoothAt c q (J (logRadius x)) hc hq hx i j
  apply hf.congr_of_eventuallyEq
  have hne : ∀ᶠ y : Coord n in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  rcases hJ (logRadius x) with hconst | hround
  · have h := (logRadius_smoothAt hx).continuousAt.eventually hconst
    filter_upwards [hne, h] with y hy hJy
    simp only [rawCoefficient, ite_eq_right hy, hJy]
  · have h := (logRadius_smoothAt hx).continuousAt.eventually hround
    filter_upwards [hne, h] with y hy hqy
    simp [rawCoefficient, hy, hqy, tensor]

lemma rawCoefficient_euclidean {n : ℕ} (c q : ℝ → ℝ)
    (J : ℝ → ComplexStructure (Fin n)) {T : ℝ}
    (hc : ∀ t ≤ T, c t = 1) (hq : ∀ t ≤ T, q t = 1)
    {x : Coord n} (hx : radius x < Real.exp T) : rawCoefficient c q J x = 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [rawCoefficient, hx0]
  · have ht : logRadius x ≤ T := ((radius_exp_bound hx0).2 hx).le
    simp [rawCoefficient, hx0, hc _ ht, hq _ ht, tensor]

lemma rawCoefficient_smooth {n : ℕ} (c q : ℝ → ℝ)
    (J : ℝ → ComplexStructure (Fin n))
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (hJ : ∀ t, (∀ᶠ s in 𝓝 t, J s = J t) ∨ (∀ᶠ s in 𝓝 t, q s = 1))
    {T : ℝ} (hc0 : ∀ t ≤ T, c t = 1) (hq0 : ∀ t ≤ T, q t = 1)
    (i j : Fin n) : ContDiff ℝ ∞ (fun y => rawCoefficient c q J y i j) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    have he : ∀ᶠ y : Coord n in 𝓝 0, radius y < Real.exp T :=
      (radius_continuous.tendsto 0).eventually (eventually_lt_nhds (by simpa using Real.exp_pos T))
    have hf : ContDiffAt ℝ ∞ (fun _ : Coord n => (1 : Matrix (Fin n) (Fin n) ℝ) i j) 0 :=
      contDiffAt_const
    apply hf.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [rawCoefficient_euclidean c q J hc0 hq0 hy]
  · exact rawCoefficient_smoothAt_nonzero c q J hc hq hJ hx i j

end HarmonicCounterexample.Cartesian

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Cartesian
open Berger

/-- A concrete smooth metric from the manuscript's logarithmic Berger data.
The local constancy alternative encodes switching J only inside round gaps. -/
def bergerMetric {n : ℕ} (c q : ℝ → ℝ) (J : ℝ → ComplexStructure (Fin n))
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (hcp : ∀ t, 0 < c t) (hqp : ∀ t, 0 < q t)
    (hJ : ∀ t, (∀ᶠ s in 𝓝 t, J s = J t) ∨ (∀ᶠ s in 𝓝 t, q s = 1))
    {T : ℝ} (hc0 : ∀ t ≤ T, c t = 1) (hq0 : ∀ t ≤ T, q t = 1) : SmoothMetric n where
  coeff := rawCoefficient c q J
  smooth := rawCoefficient_smooth c q J hc hq hJ hc0 hq0
  positive := rawCoefficient_posDef c q J hcp hqp

end HarmonicCounterexample.Cartesian

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PolynomialControl
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

namespace HarmonicCounterexample.Control
variable {𝕜 ι : Type*} [CommRing 𝕜] [Fintype ι] [DecidableEq ι]

def linearFieldMap : Matrix ι ι 𝕜 →ₗ[𝕜] Module.End 𝕜 (MvPolynomial ι 𝕜) where
  toFun M := (linearField M).toLinearMap
  map_add' M N := by rw [linearField_add]; rfl
  map_smul' c M := by rw [linearField_smul]; rfl

end HarmonicCounterexample.Control

end

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Angular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger
variable {n : ℕ}

lemma pderiv_commute (P : PolynomialSpace n) (i j : Fin n) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P k hp =>
    simp only [pderiv_mul,map_add,pderiv_X,hp]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j; rfl
    · subst i; simp [Ne.symm hj]
    · subst j; simp [Ne.symm hi]
    · simp [Ne.symm hi,Ne.symm hj]

/-- Infinitesimal linear coordinate motion: `(M x) · ∇`. -/
def polynomialRotation (M : Mat n) : PolynomialSpace n →ₗ[ℝ] PolynomialSpace n :=
  ∑ i : Fin n, ∑ j : Fin n, M i j •
    ((LinearMap.mulLeft ℝ (X j)).comp (pderiv i).toLinearMap)

lemma polynomialRotation_apply (M : Mat n) (P : PolynomialSpace n) :
    polynomialRotation M P = ∑ i,∑ j,M i j • (X j*pderiv i P) := by
  simp [polynomialRotation]

lemma polynomialRotation_homogeneous {P : PolynomialSpace n} {l : ℕ}
    (hP : P.IsHomogeneous l) (M : Mat n) : (polynomialRotation M P).IsHomogeneous l := by
  rw [polynomialRotation_apply]
  by_cases hl : l = 0
  · have hc : P = C (P.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous (Fin n)).2 (hl ▸ hP))
    rw [hc]
    simp only [pderiv_C,mul_zero,smul_zero,Finset.sum_const_zero]
    exact isHomogeneous_zero (Fin n) ℝ l
  · apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.sum
    intro j _
    apply (homogeneousSubmodule (Fin n) ℝ l).smul_mem
    have h := (isHomogeneous_X ℝ j).mul (hP.pderiv (i := i))
    have he : 1+(l-1) = l := by omega
    change (X j*pderiv i P).IsHomogeneous l
    simpa only [he] using h

lemma pderiv_rotation_term (P : PolynomialSpace n) (c : ℝ) (i j k : Fin n) :
    pderiv k (c • (X j*pderiv i P)) =
      c • (X j*pderiv i (pderiv k P)) + if k = j then c • pderiv i P else 0 := by
  rw [(pderiv k).map_smul,pderiv_mul,pderiv_commute P k i]
  by_cases h : k = j
  · subst j
    simp only [pderiv_X_self,one_mul,smul_add,ite_true, if_true]
    exact add_comm _ _
  · rw [pderiv_X_of_ne (Ne.symm h)]
    simp [h]

lemma pderiv_rotation (M : Mat n) (P : PolynomialSpace n) (k : Fin n) :
    pderiv k (polynomialRotation M P) = polynomialRotation M (pderiv k P)+
      ∑ i,M i k • pderiv i P := by
  simp only [polynomialRotation_apply,map_sum,pderiv_rotation_term,Finset.sum_add_distrib]
  simp

lemma polynomialLaplacian_apply (P : PolynomialSpace n) :
    polynomialLaplacian P = ∑ i : Fin n,pderiv i (pderiv i P) := by
  simp [polynomialLaplacian]

lemma laplacian_rotation (M : Mat n) (P : PolynomialSpace n) :
    polynomialLaplacian (polynomialRotation M P) =
      polynomialRotation M (polynomialLaplacian P)+
        (2 : ℝ) • (∑ k : Fin n,∑ i : Fin n,M i k • pderiv k (pderiv i P)) := by
  simp only [polynomialLaplacian_apply,pderiv_rotation,map_add,map_sum,
    Derivation.map_smul,Finset.sum_add_distrib]
  have hcomm : (∑ k : Fin n,∑ i : Fin n,M i k • pderiv i (pderiv k P)) =
      ∑ k : Fin n,∑ i : Fin n,M i k • pderiv k (pderiv i P) := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_commute P i k]
  rw [hcomm]
  module

lemma laplacian_rotation_skew (M : Mat n) (hM : ∀ i j,M i j = -M j i)
    (P : PolynomialSpace n) :
    polynomialLaplacian (polynomialRotation M P) = polynomialRotation M (polynomialLaplacian P) := by
  have hs : (∑ k : Fin n,∑ i : Fin n,M i k • pderiv k (pderiv i P)) = 0 := by
    let S := ∑ k : Fin n,∑ i : Fin n,M i k • pderiv k (pderiv i P)
    have he : S = -S := by
      unfold S
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [hM k i,pderiv_commute P i k,neg_smul,neg_neg]
    have : (2 : ℝ) • S = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 he
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  rw [laplacian_rotation,hs,smul_zero,add_zero]

instance harmonicPolynomials_finite (n l : ℕ) : FiniteDimensional ℝ (harmonicPolynomials n l) := by
  let : FiniteDimensional ℝ (homogeneousSubmodule (Fin n) ℝ l) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin n) ℝ l)
  exact Submodule.finiteDimensional_of_le (show harmonicPolynomials n l ≤
    homogeneousSubmodule (Fin n) ℝ l from inf_le_left)

def rotation (J : ComplexStructure (Fin n)) (l : ℕ) :
    harmonicPolynomials n l →ₗ[ℝ] harmonicPolynomials n l where
  toFun P := ⟨polynomialRotation J.matrix P, polynomialRotation_homogeneous P.property.1 _, by
    change polynomialLaplacian (polynomialRotation J.matrix (P : PolynomialSpace n)) = 0
    rw [laplacian_rotation_skew]
    · rw [show polynomialLaplacian (P : PolynomialSpace n) = 0 from P.property.2,map_zero]
    · intro i j
      exact congrFun (congrFun J.skew j) i⟩
  map_add' P Q := Subtype.ext (map_add _ _ _)
  map_smul' c P := Subtype.ext (map_smul _ _ _)


end HarmonicCounterexample.Angular

end

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Finsupp
variable {n : ℕ}

/-- Positive factorial monomial weights of the real Fischer form. -/
def factorialWeight (d : Fin n →₀ ℕ) : ℝ := ∏ i : Fin n, (d i).factorial

lemma factorialWeight_pos (d : Fin n →₀ ℕ) : 0 < factorialWeight d := by
  apply Finset.prod_pos
  intro i _
  exact_mod_cast Nat.factorial_pos (d i)

lemma factorialWeight_add_single (d : Fin n →₀ ℕ) (i : Fin n) :
    factorialWeight (d+single i 1) = ((d i:ℝ)+1)*factorialWeight d := by
  classical
  unfold factorialWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j : Fin n => ((d j).factorial:ℝ)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, (((d+single i 1 : Fin n →₀ ℕ) j).factorial:ℝ)) =
      ∏ j ∈ Finset.univ.erase i, ((d j).factorial:ℝ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Ne.symm (Finset.mem_erase.1 hj).1]
  rw [he]
  simp only [Finsupp.add_apply,single_eq_same,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- Fischer bilinear form on the actual polynomial coefficient module. -/
def fischer : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun d => factorialWeight d • lcoeff ℝ d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma fischer_monomial (d : Fin n →₀ ℕ) (c : ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    fischer (monomial d c) Q = c*factorialWeight d*Q.coeff d := by
  change (Finsupp.linearCombination ℝ (fun e : Fin n →₀ ℕ =>
    factorialWeight e • lcoeff ℝ e) (single d c)) Q = _
  rw [Finsupp.linearCombination_single]
  change c*(factorialWeight d*Q.coeff d) = _
  ring

lemma fischer_apply (P Q : MvPolynomial (Fin n) ℝ) :
    fischer P Q = ∑ d ∈ P.support, P.coeff d*factorialWeight d*Q.coeff d := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,LinearMap.sum_apply,fischer_monomial]

lemma fischer_symm (P Q : MvPolynomial (Fin n) ℝ) : fischer P Q = fischer Q P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial e b =>
      simp only [fischer_monomial,coeff_monomial]
      by_cases h : d = e
      · subst e; simp only [ite_true, if_true] <;> ring
      · simp [h,Ne.symm h]
    | add Q R hq hr => simp only [map_add,LinearMap.add_apply,hq,hr]
  | add P R hp hr => simp only [map_add,LinearMap.add_apply,hp,hr]

lemma fischer_nonneg (P : MvPolynomial (Fin n) ℝ) : 0 ≤ fischer P P := by
  rw [fischer_apply]
  apply Finset.sum_nonneg
  intro d _
  nlinarith [factorialWeight_pos d,sq_nonneg (P.coeff d)]

lemma fischer_definite {P : MvPolynomial (Fin n) ℝ} (h : fischer P P = 0) : P = 0 := by
  rw [fischer_apply] at h
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun d (_ : d ∈ P.support) =>
    show 0 ≤ P.coeff d*factorialWeight d*P.coeff d by
      nlinarith [factorialWeight_pos d,sq_nonneg (P.coeff d)])).1 h
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ P.support
  · rcases mul_eq_zero.1 (hh d hd) with h | h
    · exact (mul_eq_zero.1 h).resolve_right (factorialWeight_pos d).ne'
    · exact h
  · exact MvPolynomial.notMem_support_iff.1 hd

lemma fischer_mul_X (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    fischer (P*X i) Q = fischer P (pderiv i Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [← pow_one (X i),← monomial_add_single,fischer_monomial,fischer_monomial,
      coeff_pderiv,factorialWeight_add_single]
    ring
  | add P R hp hr => simp only [add_mul,map_add,LinearMap.add_apply,hp,hr]

lemma fischer_pderiv (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    fischer (pderiv i P) Q = fischer P (Q*X i) := by
  calc
    _ = fischer Q (pderiv i P) := fischer_symm _ _
    _ = fischer (Q*X i) P := (fischer_mul_X Q P i).symm
    _ = _ := fischer_symm _ _

/-- The actual polynomial norm is positive definite, not a formal assumed
round-space inner product. Its restriction is rotation invariant. -/
@[instance_reducible]
def fischerCore (n : ℕ) : InnerProductSpace.Core ℝ (MvPolynomial (Fin n) ℝ) where
  inner := fun P Q => fischer P Q
  conj_inner_symm P Q := by simpa only [conj_trivial] using fischer_symm Q P
  re_inner_nonneg P := fischer_nonneg P
  add_left P Q R := by simp only [map_add,LinearMap.add_apply]
  smul_left P Q c := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,conj_trivial]
  definite := fun _ h => fischer_definite h

end HarmonicCounterexample.Angular

end

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Finsupp
variable {n : ℕ}

instance homogeneous_finite (n l : ℕ) : FiniteDimensional ℝ (homogeneousSubmodule (Fin n) ℝ l) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg (Fin n) ℝ l)

end HarmonicCounterexample.Angular

end

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix
variable {n : ℕ}

/-- The infinitesimal rotation has its genuine Fischer adjoint. -/
lemma fischer_rotation (M : Mat n) (P Q : PolynomialSpace n) :
    fischer (polynomialRotation M P) Q = fischer P (polynomialRotation M.transpose Q) := by
  simp only [polynomialRotation_apply,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [mul_comm (X j),fischer_mul_X,fischer_pderiv,mul_comm _ (X i)]

lemma polynomialRotation_transpose_skew (M : Mat n) (hM : ∀ i j,M i j = -M j i)
    (P : PolynomialSpace n) : polynomialRotation M.transpose P = -polynomialRotation M P := by
  simp only [polynomialRotation_apply,Matrix.transpose_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hM j i,neg_smul]

lemma fischer_rotation_skew (M : Mat n) (hM : ∀ i j,M i j = -M j i)
    (P Q : PolynomialSpace n) :
    fischer (polynomialRotation M P) Q = -fischer P (polynomialRotation M Q) := by
  rw [fischer_rotation,polynomialRotation_transpose_skew M hM,map_neg]

/-- A sum of Fischer pairings satisfies Cauchy--Schwarz; this avoids introducing
any assumed angular norm or a topological completion of the polynomial module. -/
lemma fischer_family_cauchy {ι : Type*} [Fintype ι]
    (P Q : ι → PolynomialSpace n) :
    (∑ i,fischer (P i) (Q i))^2 ≤
      (∑ i,fischer (P i) (P i))*(∑ i,fischer (Q i) (Q i)) := by
  have hp (t : ℝ) : 0 ≤ (∑ i,fischer (P i) (P i))*t^2+
      (2*(∑ i,fischer (P i) (Q i)))*t+(∑ i,fischer (Q i) (Q i)) := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => fischer_nonneg (t • P i+Q i))
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
    have he : (∑ i,fischer (Q i) (P i)) = ∑ i,fischer (P i) (Q i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact fischer_symm _ _
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
    rw [he] at h
    nlinarith
  have h := discrim_le_zero (fun t => by simpa only [sq] using hp t)
  unfold discrim at h
  nlinarith

lemma fischer_gradient_energy {l : ℕ} {P : PolynomialSpace n} (hP : P.IsHomogeneous l) :
    (∑ i : Fin n,fischer (pderiv i P) (pderiv i P)) = (l:ℝ)*fischer P P := by
  calc
    _ = fischer P (∑ i : Fin n,X i*pderiv i P) := by
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [fischer_pderiv,mul_comm]
    _ = _ := by
      rw [hP.sum_X_mul_pderiv]
      rw [map_nsmul]
      simp only [nsmul_eq_mul]

/-- Orthogonal change of the gradient preserves its Fischer energy. -/
lemma fischer_gradient_orthogonal (M : Mat n)
    (hM : ∀ i k, (∑ j : Fin n,M i j*M k j) = if i = k then 1 else 0)
    (P : PolynomialSpace n) :
    (∑ j : Fin n,fischer (∑ i : Fin n,M i j • pderiv i P)
      (∑ k : Fin n,M k j • pderiv k P)) =
      ∑ i : Fin n,fischer (pderiv i P) (pderiv i P) := by
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have he (k : Fin n) :
      (∑ j : Fin n,M i j*(M k j*fischer (pderiv k P) (pderiv i P))) =
      (if i = k then 1 else 0)*fischer (pderiv k P) (pderiv i P) := by
    rw [← hM i k,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [he,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]

end HarmonicCounterexample.Angular

end

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix
variable {n : ℕ}

lemma polynomialRotation_gradient (M : Mat n) (P : PolynomialSpace n) :
    polynomialRotation M P = ∑ j : Fin n,X j*(∑ i : Fin n,M i j • pderiv i P) := by
  rw [polynomialRotation_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum,mul_smul_comm]

/-- The sharp degree-l rotation bound, proved on genuine polynomials by
Fischer duality, Euler's identity, and Cauchy--Schwarz. -/
lemma fischer_rotation_bound (M : Mat n)
    (hM : ∀ i k, (∑ j : Fin n,M i j*M k j) = if i = k then 1 else 0)
    {P : PolynomialSpace n} {l : ℕ} (hP : P.IsHomogeneous l) :
    fischer (polynomialRotation M P) (polynomialRotation M P) ≤
      (l:ℝ)^2*fischer P P := by
  let R : Fin n → PolynomialSpace n := fun j => ∑ i : Fin n,M i j • pderiv i P
  have he : fischer (polynomialRotation M P) (polynomialRotation M P) =
      ∑ j : Fin n,fischer (R j) (pderiv j (polynomialRotation M P)) := by
    conv_lhs => arg 1; rw [polynomialRotation_gradient]
    simp only [map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (X j),fischer_mul_X]
  have hR : (∑ j : Fin n,fischer (R j) (R j)) = (l:ℝ)*fischer P P :=
    (fischer_gradient_orthogonal M hM P).trans (fischer_gradient_energy hP)
  have hS := fischer_gradient_energy (polynomialRotation_homogeneous hP M)
  have hc := fischer_family_cauchy R (fun j => pderiv j (polynomialRotation M P))
  rw [← he,hR,hS] at hc
  have hn := fischer_nonneg (polynomialRotation M P)
  by_cases hz : fischer (polynomialRotation M P) (polynomialRotation M P) = 0
  · rw [hz]
    exact mul_nonneg (sq_nonneg _) (fischer_nonneg P)
  · have hp := lt_of_le_of_ne hn (Ne.symm hz)
    apply le_of_mul_le_mul_right (b := fischer (polynomialRotation M P) (polynomialRotation M P)) _ hp
    nlinarith

lemma fischer_square_rotation_nonpos (M : Mat n) (hM : ∀ i j,M i j = -M j i)
    (P : PolynomialSpace n) :
    fischer P (polynomialRotation M (polynomialRotation M P)) ≤ 0 := by
  have h := fischer_nonneg (polynomialRotation M P)
  rw [fischer_rotation_skew M hM] at h
  linarith

lemma fischer_square_rotation_lower (M : Mat n) (hSkew : ∀ i j,M i j = -M j i)
    (hOrth : ∀ i k, (∑ j : Fin n,M i j*M k j) = if i = k then 1 else 0)
    {P : PolynomialSpace n} {l : ℕ} (hP : P.IsHomogeneous l) :
    -(l:ℝ)^2*fischer P P ≤ fischer P (polynomialRotation M (polynomialRotation M P)) := by
  have h := fischer_rotation_bound M hOrth hP
  rw [fischer_rotation_skew M hSkew] at h
  linarith

end HarmonicCounterexample.Angular

end

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger
variable {n : ℕ}

@[reducible] instance polynomialNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (PolynomialSpace n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := fischerCore n)

/-- Override the unrelated power-series coefficient topology with the topology
of the Fischer norm; the underlying polynomial algebra is unchanged. -/
@[reducible] instance polynomialUniformSpace (n : ℕ) : UniformSpace (PolynomialSpace n) :=
  (polynomialNormedAddCommGroup n).toMetricSpace.toUniformSpace

@[reducible] instance polynomialTopologicalSpace (n : ℕ) : TopologicalSpace (PolynomialSpace n) :=
  (polynomialUniformSpace n).toTopologicalSpace

@[reducible] instance polynomialInnerProductSpace (n : ℕ) : InnerProductSpace ℝ (PolynomialSpace n) :=
  InnerProductSpace.ofCore (fischerCore n).toCore

@[reducible] instance harmonicNormedAddCommGroup (n l : ℕ) : NormedAddCommGroup (harmonicPolynomials n l) :=
  Submodule.normedAddCommGroup _
@[reducible] instance harmonicSeminormedAddCommGroup (n l : ℕ) : SeminormedAddCommGroup (harmonicPolynomials n l) :=
  (harmonicNormedAddCommGroup n l).toSeminormedAddCommGroup
@[reducible] instance harmonicTopologicalSpace (n l : ℕ) : TopologicalSpace (harmonicPolynomials n l) :=
  (harmonicNormedAddCommGroup n l).toMetricSpace.toUniformSpace.toTopologicalSpace
@[reducible] instance harmonicUniformSpace (n l : ℕ) : UniformSpace (harmonicPolynomials n l) :=
  (harmonicNormedAddCommGroup n l).toMetricSpace.toUniformSpace
@[reducible] instance harmonicInnerProductSpace (n l : ℕ) : InnerProductSpace ℝ (harmonicPolynomials n l) :=
  Submodule.innerProductSpace _

instance harmonicOperatorNormSMulClass (n l : ℕ) :
    NormSMulClass ℝ (harmonicPolynomials n l →L[ℝ] harmonicPolynomials n l) :=
  @NormedSpace.toNormSMulClass ℝ (harmonicPolynomials n l →L[ℝ] harmonicPolynomials n l) _ _ _


/-- The genuine infinitesimal Hopf operator as a bounded operator on V_l. -/
def rotationCLM (J : ComplexStructure (Fin n)) (l : ℕ) :
    harmonicPolynomials n l →L[ℝ] harmonicPolynomials n l :=
  LinearMap.toContinuousLinearMap (rotation J l)

lemma rotationCLM_inner_skew (J : ComplexStructure (Fin n)) (l : ℕ)
    (P Q : harmonicPolynomials n l) :
    ⟪rotationCLM J l P,Q⟫_ℝ = -⟪P,rotationCLM J l Q⟫_ℝ := by
  exact fischer_rotation_skew J.matrix (fun i j => congrFun (congrFun J.skew j) i) _ _

lemma complexStructure_rows (J : ComplexStructure (Fin n)) (i k : Fin n) :
    (∑ j : Fin n,J.matrix i j*J.matrix k j) = if i = k then 1 else 0 := by
  have hm : J.matrix * J.matrix.transpose = 1 := by
    rw [J.skew,mul_neg,J.square,neg_neg]
  have h := congrFun (congrFun hm i) k
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h

lemma rotationCLM_square_symmetric (J : ComplexStructure (Fin n)) (l : ℕ) :
    (rotationCLM J l*rotationCLM J l).IsSymmetric := by
  intro P Q
  change ⟪rotationCLM J l (rotationCLM J l P),Q⟫_ℝ =
    ⟪P,rotationCLM J l (rotationCLM J l Q)⟫_ℝ
  rw [rotationCLM_inner_skew,rotationCLM_inner_skew,neg_neg]

lemma rotationCLM_square_nonpos (J : ComplexStructure (Fin n)) (l : ℕ)
    (P : harmonicPolynomials n l) : ⟪P,(rotationCLM J l*rotationCLM J l) P⟫_ℝ ≤ 0 := by
  exact fischer_square_rotation_nonpos J.matrix
    (fun i j => congrFun (congrFun J.skew j) i) _

lemma rotationCLM_square_lower (J : ComplexStructure (Fin n)) (l : ℕ)
    (P : harmonicPolynomials n l) :
    -(l:ℝ)^2*‖P‖^2 ≤ ⟪P,(rotationCLM J l*rotationCLM J l) P⟫_ℝ := by
  have h := fischer_square_rotation_lower J.matrix
    (fun i j => congrFun (congrFun J.skew j) i) (complexStructure_rows J) P.property.1
  change -(l:ℝ)^2*⟪P,P⟫_ℝ ≤ ⟪P,(rotationCLM J l*rotationCLM J l) P⟫_ℝ at h
  simpa only [real_inner_self_eq_norm_sq] using h

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular Berger Berger.ComplexStructure ComplexStarModule
open scoped BigOperators

lemma linearField_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (P : MvPolynomial ι R) :
    MvPolynomial.map f (linearField M P)=linearField (M.map f) (MvPolynomial.map f P) := by
  simp only [linearField_apply,map_sum,smul_eq_C_mul,map_mul,map_C,map_X,pderiv_map]
  rfl

lemma rotation_eq_field {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ) :
    Angular.polynomialRotation M P=linearField M P := by
  rw [Angular.polynomialRotation_apply,linearField_apply]

lemma harmonicField_star (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    ∀ x,harmonicField l J (star x)=
      star (harmonicField l J x) := by
  intro x
  exact (spaceRealConjugation_harmonicField l J x).symm

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_AngularTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix HarmonicCounterexample.Control
open scoped BigOperators
variable {n : ℕ}

def planeMatrix (i j : Fin n) : Mat n := fun a b =>
  (if a=i then if b=j then 1 else 0 else 0)-(if a=j then if b=i then 1 else 0 else 0)

lemma planeMatrix_skew (i j : Fin n) (a b : Fin n) : planeMatrix i j a b = -planeMatrix i j b a := by
  simp only [planeMatrix,← ite_and,and_comm]
  ring

lemma planeField_apply (i j : Fin n) (P : PolynomialSpace n) :
    polynomialRotation (planeMatrix i j) P=X j*pderiv i P-X i*pderiv j P := by
  simp [polynomialRotation_apply,planeMatrix,sub_smul,Finset.sum_sub_distrib]

def plane (l : ℕ) (i j : Fin n) : Module.End ℝ (harmonicPolynomials n l) where
  toFun P := ⟨polynomialRotation (planeMatrix i j) P,
    polynomialRotation_homogeneous P.property.1 _,by
      change polynomialLaplacian _=0
      rw [laplacian_rotation_skew _ (planeMatrix_skew i j),P.property.2,map_zero]⟩
  map_add' P Q := Subtype.ext (map_add _ _ _)
  map_smul' c P := Subtype.ext (map_smul _ _ _)

lemma plane_val (l : ℕ) (i j : Fin n) (P : harmonicPolynomials n l) :
    (plane l i j P).val=X j*pderiv i P.val-X i*pderiv j P.val := planeField_apply i j P.val

lemma plane_self (l : ℕ) (i : Fin n) : plane l i i=0 := by
  apply LinearMap.ext;intro P;apply Subtype.ext;simp only [plane_val,sub_self,LinearMap.zero_apply,Submodule.coe_zero]

lemma plane_swap (l : ℕ) (i j : Fin n) : plane l j i= -plane l i j := by
  apply LinearMap.ext;intro P;apply Subtype.ext;simp only [plane_val,LinearMap.neg_apply,Submodule.coe_neg] <;> ring

lemma planeMatrix_eq_single (i j : Fin n) :
    planeMatrix i j=Matrix.single i j 1-Matrix.single j i 1 := by
  ext a b
  simp only [planeMatrix,← ite_and,Matrix.sub_apply,Matrix.single_apply]
  congr 1 <;> congr 1 <;> exact propext (by tauto)

lemma single_product (i j k r : Fin n) :
    (Matrix.single i j (1:ℝ))*Matrix.single k r 1=
      if j=k then Matrix.single i r 1 else 0 := by
  by_cases h : j=k
  · subst k;simp
  · simp [h]

lemma indicator_sub {A : Type*} [AddGroup A] (p : Prop) [Decidable p] (x y : A) :
    (if p then x-y else 0)=(if p then x else 0)-(if p then y else 0) := by
  by_cases h : p <;> simp [h]

lemma map_indicator {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (p : Prop) [Decidable p] (x : A) :
    f (if p then x else 0)=(if p then f x else 0) := by
  by_cases h : p <;> simp [h]

lemma planeMatrix_commutator (i j k r : Fin n) :
    planeMatrix k r*planeMatrix i j-planeMatrix i j*planeMatrix k r=
      (if i=r then planeMatrix k j else 0) -(if j=r then planeMatrix k i else 0)
       -(if i=k then planeMatrix r j else 0)+(if j=k then planeMatrix r i else 0) := by
  simp only [planeMatrix_eq_single,mul_sub,sub_mul,single_product]
  simp only [indicator_sub,eq_comm (a:=r) (b:=i),eq_comm (a:=r) (b:=j),
    eq_comm (a:=k) (b:=i),eq_comm (a:=k) (b:=j)]
  abel

lemma plane_field_val (l : ℕ) (i j : Fin n) (P : harmonicPolynomials n l) :
    (plane l i j P).val=linearField (planeMatrix i j) P.val :=
  rotation_eq_field _ _

lemma linearFieldMap_apply (M : Mat n) (P : PolynomialSpace n) :
    linearFieldMap M P=linearField M P := rfl

lemma plane_bracket (l : ℕ) (i j k r : Fin n) :
    plane l i j*plane l k r-plane l k r*plane l i j =
      (if i=r then plane l k j else 0) -(if j=r then plane l k i else 0)
       -(if i=k then plane l r j else 0)+(if j=k then plane l r i else 0) := by
  have hf := congrArg (linearFieldMap (𝕜:=ℝ)) (planeMatrix_commutator i j k r)
  simp only [map_sub,map_add,map_indicator] at hf
  apply LinearMap.ext;intro P;apply Subtype.ext
  have hh := DFunLike.congr_fun (linearField_bracket (planeMatrix i j) (planeMatrix k r)) P.val
  change _=linearFieldMap _ P.val at hh
  rw [map_sub,hf] at hh
  by_cases h₁ : i=r <;> by_cases h₂ : j=r <;>
    by_cases h₃ : i=k <;> by_cases h₄ : j=k <;>
    simp_all only [not_true_eq_false,ite_true, if_true,ite_false, if_false,Module.End.mul_apply,
      LinearMap.sub_apply,LinearMap.add_apply,Submodule.coe_sub,Submodule.coe_add,
      Submodule.coe_zero,LinearMap.zero_apply,plane_field_val,
      Derivation.commutator_apply,linearFieldMap_apply]

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix HarmonicCounterexample.Control
open scoped BigOperators
variable {n : ℕ} (l : ℕ)

section GenericEnd
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
lemma end_sub_zero (A:Module.End ℝ V) : A-0=A := sub_zero A
lemma end_zero_sub (A:Module.End ℝ V) : 0-A= -A := zero_sub A
lemma end_zero_add (A:Module.End ℝ V) : 0+A=A := zero_add A
lemma end_add_zero (A:Module.End ℝ V) : A+0=A := add_zero A
lemma end_neg_mul (A B:Module.End ℝ V) : (-A)*B= -(A*B) := neg_mul A B
lemma end_mul_neg (A B:Module.End ℝ V) : A*(-B)= -(A*B) := mul_neg A B
lemma end_mul_zero (A:Module.End ℝ V) : A*0=0 := mul_zero A
lemma end_trace_neg (A:Module.End ℝ V) : LinearMap.trace ℝ V (-A)= -LinearMap.trace ℝ V A := map_neg _ _
lemma end_trace_smul (c:ℝ) (A:Module.End ℝ V) : LinearMap.trace ℝ V (c • A)=
    c*LinearMap.trace ℝ V A := map_smul _ _ _
lemma end_trace_sum {α:Type*} (s:Finset α) (A:α→Module.End ℝ V) :
    LinearMap.trace ℝ V (∑a∈s,A a)=∑a∈s,LinearMap.trace ℝ V (A a) := map_sum _ _ _
end GenericEnd

lemma plane_triple' {i j k : Fin n} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    plane l i j*plane l j k-plane l j k*plane l i j= -plane l i k := by
  rw [plane_bracket]
  simp only [hij,hik,hjk,ite_true, if_true,ite_false, if_false,end_sub_zero,end_zero_add]
  rw [plane_swap]

lemma plane_disjoint {i j k r : Fin n} (hik : i≠k) (hir : i≠r) (hjk : j≠k) (hjr : j≠r) :
    plane l i j*plane l k r-plane l k r*plane l i j=0 := by
  rw [plane_bracket];simp only [hik,hir,hjk,hjr,ite_false, if_false,end_sub_zero,end_add_zero]

lemma trace_comm_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B : Module.End ℝ V) : LinearMap.trace ℝ V ((A*B-B*A)*A)=0 := by
  rw [sub_mul,map_sub]
  exact sub_eq_zero.mpr (LinearMap.trace_mul_cycle ℝ B A A).symm

def planePair (i j k r : Fin n) : ℝ :=
  LinearMap.trace ℝ (harmonicPolynomials n l) (plane l i j*plane l k r)

lemma pair_comm (i j k r : Fin n) : planePair l i j k r=planePair l k r i j :=
  LinearMap.trace_mul_comm _ _ _

lemma pair_self (i k r : Fin n) : planePair l i i k r=0 := by
  simp [planePair,plane_self]

lemma pair_swap_left (i j k r : Fin n) : planePair l j i k r= -planePair l i j k r := by
  unfold planePair
  rw [plane_swap l i j,end_neg_mul,end_trace_neg]

lemma pair_swap_right (i j k r : Fin n) : planePair l i j r k= -planePair l i j k r := by
  unfold planePair
  rw [plane_swap l k r,end_mul_neg,end_trace_neg]

lemma pair_shared {i j k : Fin n} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    planePair l i j i k=0 := by
  have h := trace_comm_self (plane l i j) (plane l j k)
  rw [plane_triple' l hij hik hjk,end_neg_mul,end_trace_neg] at h
  rw [pair_comm]
  exact neg_eq_zero.mp h

lemma pair_square_shared {i j k : Fin n} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    planePair l i j i j=planePair l i k i k := by
  have h := LinearMap.trace_lie_mul_eq (plane l i j) (plane l j k) (plane l i k)
  simp only [Ring.lie_def] at h
  rw [plane_triple' l hij hik hjk] at h
  have hc : plane l j k*plane l i k-plane l i k*plane l j k= -plane l i j := by
    rw [plane_bracket]
    simp only [hjk,Ne.symm hij,Ne.symm hik,ite_true, if_true,ite_false, if_false,
      end_sub_zero,end_zero_sub,end_add_zero]
  rw [hc,end_neg_mul,end_mul_neg,end_trace_neg,end_trace_neg] at h
  exact neg_injective h.symm

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open scoped BigOperators
variable {n : ℕ} (l : ℕ)

lemma fifth_index (hn : 5≤n) (i j k r : Fin n) :
    ∃ a : Fin n,a≠i ∧ a≠j ∧ a≠k ∧ a≠r := by
  have hc : ({i,j,k,r}:Finset (Fin n)).card ≤ 4 := by
    calc
      _ ≤ ({j,k,r}:Finset (Fin n)).card+1 := Finset.card_insert_le _ _
      _ ≤ (({k,r}:Finset (Fin n)).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ ((({r}:Finset (Fin n)).card+1)+1)+1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ = 4 := by simp
  by_contra h
  have hall : (Finset.univ : Finset (Fin n)) ⊆ {i,j,k,r} := by
    intro a _
    by_contra ha
    exact h ⟨a,by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using ha⟩
  have hh := Finset.card_le_card hall
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  omega

lemma pair_square_swap (i j : Fin n) : planePair l i j i j=planePair l j i j i := by
  rw [pair_swap_left l i j j i,pair_swap_right l i j i j,neg_neg]

lemma pair_square_common {i j k : Fin n} (hij : i≠j) (hik : i≠k) :
    planePair l i j i j=planePair l i k i k := by
  by_cases h : j=k
  · subst k;rfl
  · exact pair_square_shared l hij hik h

lemma pair_square_all (hn : 5≤n) {i j k r : Fin n} (hij : i≠j) (hkr : k≠r) :
    planePair l i j i j=planePair l k r k r := by
  obtain ⟨a,hai,haj,hak,har⟩ := fifth_index hn i j k r
  calc
    _ = planePair l i a i a := pair_square_common l hij (Ne.symm hai)
    _ = planePair l a i a i := pair_square_swap l i a
    _ = planePair l a k a k := pair_square_common l hai hak
    _ = planePair l k a k a := pair_square_swap l a k
    _ = _ := pair_square_common l (Ne.symm hak) hkr

lemma pair_disjoint_zero (hn : 5≤n) {i j k r : Fin n} (hij : i≠j)
    (_ : i≠k) (_ : i≠r) (hjk : j≠k) (hjr : j≠r) : planePair l i j k r=0 := by
  obtain ⟨a,hai,haj,hak,har⟩ := fifth_index hn i j k r
  have h := LinearMap.trace_lie_mul_eq (plane l i a) (plane l a j) (plane l k r)
  simp only [Ring.lie_def] at h
  rw [plane_triple' l (Ne.symm hai) hij haj,plane_disjoint l hak har hjk hjr] at h
  simp only [end_mul_zero,map_zero,end_neg_mul,end_trace_neg] at h
  exact neg_eq_zero.mp h

lemma pair_formula (hn : 5≤n) (i₀ j₀ : Fin n) (h₀ : i₀≠j₀) (i j k r : Fin n) :
    planePair l i j k r=
      (if i=k ∧ j=r then planePair l i₀ j₀ i₀ j₀ else 0)-
      (if i=r ∧ j=k then planePair l i₀ j₀ i₀ j₀ else 0) := by
  by_cases hij : i=j
  · subst j;simp [pair_self,and_comm]
  by_cases hkr : k=r
  · subst r;rw [pair_comm,pair_self];simp
  by_cases hik : i=k
  · subst k
    by_cases hjr : j=r
    · subst r;rw [pair_square_all l hn hij h₀];simp [hij,Ne.symm hij]
    · rw [pair_shared l hij hkr hjr];simp [hjr,hkr]
  by_cases hir : i=r
  · subst r
    rw [pair_swap_right l i j i k]
    by_cases hjk : j=k
    · subst k;rw [pair_square_all l hn hij h₀];simp [hij]
    · rw [pair_shared l hij hik hjk];simp [hik,hjk]
  by_cases hjk : j=k
  · subst k
    rw [pair_swap_left l j i j r,pair_shared l (Ne.symm hij) hkr hir]
    simp [hik,hir]
  by_cases hjr : j=r
  · subst r
    rw [pair_swap_right l i j j k,pair_swap_left l j i j k,pair_shared l (Ne.symm hij) hjk hik]
    simp [hik,hir]
  rw [pair_disjoint_zero l hn hij hik hir hjk hjr]
  simp [hik,hir]

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix HarmonicCounterexample.Control
open scoped BigOperators
variable {n : ℕ}

lemma polynomial_plane_square (i j : Fin n) (P : PolynomialSpace n) :
    polynomialRotation (planeMatrix i j) (polynomialRotation (planeMatrix i j) P)=
      X j^2*pderiv i (pderiv i P)+X i^2*pderiv j (pderiv j P)-
      2*X i*X j*pderiv i (pderiv j P)-X i*pderiv i P-X j*pderiv j P+
      (if i=j then 2*X i*pderiv i P else 0) := by
  simp only [planeField_apply,map_sub,pderiv_mul]
  by_cases h : i=j
  · subst j;simp [pderiv_X] <;> ring
  · simp [pderiv_X,h,Ne.symm h]
    rw [pderiv_commute P j i];ring

lemma euler_second {l : ℕ} {P : PolynomialSpace n} (hP : P.IsHomogeneous l) :
    (∑ i : Fin n,∑ j : Fin n,X i*X j*pderiv i (pderiv j P))=
      ((l:ℝ)*((l:ℝ)-1)) • P := by
  have he : (∑ j : Fin n,X j*pderiv j P)=(l:ℝ) • P := by
    simpa only [Nat.cast_smul_eq_nsmul] using hP.sum_X_mul_pderiv
  have hd (i : Fin n) : (∑ j : Fin n,X j*pderiv i (pderiv j P))=
      ((l:ℝ)-1) • pderiv i P := by
    have hh := congrArg (pderiv i) he
    simp only [map_sum,pderiv_mul,Finset.sum_add_distrib] at hh
    simp [pderiv_X,Pi.single_apply,ite_mul] at hh
    simp only [smul_eq_C_mul,map_sub,C_1] at *
    linear_combination hh
  calc
    _ = ∑ i : Fin n,X i*(∑ j : Fin n,X j*pderiv i (pderiv j P)) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ = ∑ i : Fin n,((l:ℝ)-1) • (X i*pderiv i P) := by
      simp only [hd,mul_smul_comm]
    _ = ((l:ℝ)-1) • ((l:ℝ) • P) := by rw [← Finset.smul_sum,he]
    _ = _ := by rw [smul_smul,mul_comm]

lemma sum_plane_square {l : ℕ} {P : PolynomialSpace n}
    (hP : P ∈ harmonicPolynomials n l) :
    (∑ i : Fin n,∑ j : Fin n,
      polynomialRotation (planeMatrix i j) (polynomialRotation (planeMatrix i j) P))=
      (-2*(l:ℝ)*((l:ℝ)+(n:ℝ)-2)) • P := by
  have hp : polynomialLaplacian P=0 := hP.2
  have h₁ : (∑ i : Fin n,∑ j : Fin n,X j^2*pderiv i (pderiv i P))=0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,← polynomialLaplacian_apply,hp,mul_zero,Finset.sum_const_zero]
  have h₂ : (∑ i : Fin n,∑ j : Fin n,X i^2*pderiv j (pderiv j P))=0 := by
    simp only [← Finset.mul_sum,← polynomialLaplacian_apply,hp,mul_zero,Finset.sum_const_zero]
  have he : (∑ i : Fin n,X i*pderiv i P)=(l:ℝ) • P := by
    simpa only [Nat.cast_smul_eq_nsmul] using hP.1.sum_X_mul_pderiv
  simp only [polynomial_plane_square,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [h₁,h₂]
  have hc : (∑ i : Fin n,∑ j : Fin n,2*X i*X j*pderiv i (pderiv j P))=
      ((2:ℝ)*((l:ℝ)*((l:ℝ)-1))) • P := by
    rw [show (2*((l:ℝ)*((l:ℝ)-1))) • P =
      (2:ℝ) • (((l:ℝ)*((l:ℝ)-1)) • P) by rw [smul_smul],← euler_second hP.1]
    simp only [Finset.smul_sum,smul_eq_C_mul,map_ofNat]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Finset.sum_nsmul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true,he]
  have hg : (∑ i : Fin n,2*X i*pderiv i P)=(2:ℝ) • ((l:ℝ) • P) := by
    rw [← he]
    simp only [Finset.smul_sum,smul_eq_C_mul,map_ofNat,mul_assoc]
  rw [hg]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_eq_C_mul,map_mul,map_sub,map_add,
    map_neg,C_1,map_natCast,map_ofNat]
  ring

lemma casimir (l : ℕ) :
    (∑ i : Fin n,∑ j : Fin n,plane l i j*plane l i j)=
      (-2*(l:ℝ)*((l:ℝ)+(n:ℝ)-2)) • (1:Module.End ℝ (harmonicPolynomials n l)) := by
  apply LinearMap.ext;intro P;apply Subtype.ext
  simpa only [LinearMap.sum_apply,Module.End.mul_apply,Submodule.coe_sum,plane_val,planeField_apply,
    LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul] using
      sum_plane_square P.property

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix HarmonicCounterexample.Control Berger
open scoped BigOperators

section Generic
variable {V α:Type*} [AddCommGroup V] [Module ℝ V]
lemma trace_smul_square (c:ℝ) (A:Module.End ℝ V) :
    LinearMap.trace ℝ V ((c • A)*(c • A))=c^2*LinearMap.trace ℝ V (A*A) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul]
  simp only [smul_eq_mul,pow_two]
variable [Fintype α]
lemma trace_square_sum (c:α→ℝ) (A:α→Module.End ℝ V) :
    LinearMap.trace ℝ V ((∑i,c i • A i)*(∑i,c i • A i))=
      ∑i,∑j,c i*c j*LinearMap.trace ℝ V (A i*A j) := by
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,
    map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring
end Generic

lemma rotation_sum_planes {n:ℕ} (J:ComplexStructure (Fin n)) (l:ℕ) :
    rotation J l=(1/2:ℝ) • ∑i:Fin n,∑j:Fin n,J.matrix i j • plane l i j := by
  apply LinearMap.ext;intro P;apply Subtype.ext
  change polynomialRotation J.matrix P.val = _
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,Submodule.coe_smul,Submodule.coe_sum,plane_val,
    smul_sub,Finset.sum_sub_distrib,polynomialRotation_apply]
  have hs : (∑i:Fin n,∑j:Fin n,J.matrix i j • (X i*pderiv j P.val))=
      -(∑i:Fin n,∑j:Fin n,J.matrix i j • (X j*pderiv i P.val)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    have h : J.matrix j i= -J.matrix i j := congrFun (congrFun J.skew i) j
    rw [h,neg_smul]
  rw [hs]
  module

lemma plane_square_trace16 (l:ℕ) :
    240*planePair l (0:Fin 16) 1 0 1=
      (-2*(l:ℝ)*((l:ℝ)+14))*(Module.finrank ℝ (harmonicPolynomials 16 l):ℝ) := by
  have h := congrArg (LinearMap.trace ℝ (harmonicPolynomials 16 l)) (casimir (n:=16) l)
  simp only [end_trace_sum,end_trace_smul,LinearMap.trace_one] at h
  change (∑i:Fin 16,∑j:Fin 16,planePair l i j i j)=_ at h
  have he (i j:Fin 16) : planePair l i j i j=
      if i=j then 0 else planePair l (0:Fin 16) 1 0 1 := by
    by_cases hij:i=j
    · subst j;simp [pair_self]
    · rw [ite_eq_right hij]
      exact pair_square_all l (by norm_num) hij (by decide)
  have hh : (∑i:Fin 16,∑j:Fin 16,planePair l i j i j)=
      ∑i:Fin 16,∑j:Fin 16,if i=j then 0 else planePair l (0:Fin 16) 1 0 1 := by
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;exact he i j
  rw [hh] at h
  simp only [Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const] at h
  have hcard (i:Fin 16) : (Finset.univ.filter (fun j:Fin 16 => ¬ i=j)).card=15 := by
    have hf : Finset.univ.filter (fun j:Fin 16 => ¬ i=j)=Finset.univ.erase i := by
      ext j;simp [eq_comm]
    rw [hf,Finset.card_erase_of_mem (Finset.mem_univ i)]
    rfl
  simp only [hcard,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h
  norm_num only [nsmul_eq_mul] at h
  first | (convert h using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

lemma rotation_trace16 (J:ComplexStructure (Fin 16)) (l:ℕ) :
    LinearMap.trace ℝ (harmonicPolynomials 16 l) (rotation J l*rotation J l)=
      (8:ℝ)*planePair l (0:Fin 16) 1 0 1 := by
  classical
  rw [rotation_sum_planes,trace_smul_square]
  have hf : (∑i:Fin 16,∑j:Fin 16,J.matrix i j • plane l i j)=
      ∑p:Fin 16×Fin 16,J.matrix p.1 p.2 • plane l p.1 p.2 := by
    rw [Fintype.sum_prod_type]
  rw [hf,trace_square_sum]
  simp only [Fintype.sum_prod_type]
  change (1/2:ℝ)^2*(∑i:Fin 16,∑j:Fin 16,∑k:Fin 16,∑r:Fin 16,
    J.matrix i j*J.matrix k r*planePair l i j k r)=_
  have he (i j:Fin 16) :
      (∑k:Fin 16,∑r:Fin 16,J.matrix i j*J.matrix k r*planePair l i j k r)=
        (J.matrix i j*J.matrix i j-J.matrix i j*J.matrix j i)*planePair l (0:Fin 16) 1 0 1 := by
    have hterm (k r:Fin 16) : J.matrix i j*J.matrix k r*planePair l i j k r=
        (if i=k ∧ j=r then J.matrix i j*J.matrix k r*planePair l (0:Fin 16) 1 0 1 else 0)-
        (if i=r ∧ j=k then J.matrix i j*J.matrix k r*planePair l (0:Fin 16) 1 0 1 else 0) := by
      rw [pair_formula l (by norm_num : 5≤16) 0 1 (by decide) i j k r]
      simp only [mul_sub,mul_ite,mul_zero]
    simp only [hterm,Finset.sum_sub_distrib]
    simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
    ring
  simp only [he]
  have hs (i:Fin 16) : ∑j:Fin 16,
      (J.matrix i j*J.matrix i j-J.matrix i j*J.matrix j i)*planePair l (0:Fin 16) 1 0 1=
        2*planePair l (0:Fin 16) 1 0 1 := by
    have hj (j:Fin 16) : J.matrix j i= -J.matrix i j := congrFun (congrFun J.skew i) j
    calc
      _ = (∑j:Fin 16,J.matrix i j*J.matrix i j)*(2*planePair l (0:Fin 16) 1 0 1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl;intro j _
        rw [hj j];ring
      _ = _ := by rw [complexStructure_rows J i i];simp only [ite_true, if_true,one_mul]
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_num <;> ring

lemma rotation_square_trace16 (J:ComplexStructure (Fin 16)) (l:ℕ) :
    LinearMap.trace ℝ (harmonicPolynomials 16 l) (rotation J l*rotation J l)=
      -((l:ℝ)*((l:ℝ)+14)/15)*(Module.finrank ℝ (harmonicPolynomials 16 l):ℝ) := by
  rw [rotation_trace16]
  have h := plane_square_trace16 l
  linarith

end HarmonicCounterexample.Angular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Counting
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate

lemma binomRat_step (x : ℚ) (k : ℕ) :
    binomRat (x+1) (k+1) = binomRat x (k+1)+binomRat x k := by
  induction k with
  | zero => simp [binomRat]
  | succ k ih =>
    rw [binomRat,ih]
    simp only [binomRat,Nat.cast_add,Nat.cast_one]
    have h1 : (k:ℚ)+1 ≠ 0 := by positivity
    have h2 : (k:ℚ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

lemma binomRat_difference (x : ℚ) (k : ℕ) :
    binomRat (x+1) (k+1)-binomRat x (k+1) = binomRat x k := by
  rw [binomRat_step]; ring

lemma binomRat_product_six (x : ℚ) (j : ℕ) (hj : j < 7) :
    binomRat (x+6) (6+j) * ((6+j).choose 6 : ℚ) =
      binomRat (x+6) 6 * binomRat x j := by
  interval_cases j <;> norm_num [binomRat,Nat.choose] <;> ring

lemma reflected_binomial_six (l x : ℚ) :
    (∑ j ∈ Finset.range 7,(-1:ℚ)^j*binomRat (l+6-j) (6-j)*binomRat x j) =
      binomRat (l-x+6) 6 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [binomRat]
  ring

lemma reflected_vandermonde_six (l x : ℚ) :
    (∑ j ∈ Finset.range 7,prefixCoefficient l j * binomRat (x+6) (6+j)) =
      binomRat (x+6) 6 * binomRat (l-x+6) 6 := by
  rw [← reflected_binomial_six l x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he := binomRat_product_six x j (Finset.mem_range.1 hj)
  unfold prefixCoefficient
  linear_combination (-1:ℚ)^j*binomRat (l+6-j) (6-j)*he

lemma countPrefix_difference (l x : ℚ) :
    countPrefix l x-countPrefix l (x-1) =
      binomRat (x+6) 6 * binomRat (l-x+6) 6 := by
  simp only [countPrefix,← Finset.sum_sub_distrib,← mul_sub]
  have he (j : ℕ) : binomRat (x+7) (7+j)-binomRat (x-1+7) (7+j) =
      binomRat (x+6) (6+j) := by
    rw [show x+7=(x+6)+1 by ring,show x-1+7=x+6 by ring,
      show 7+j=(6+j)+1 by omega,binomRat_difference]
  simp_rw [he]
  exact reflected_vandermonde_six l x

lemma countPrefix_neg_one (l : ℚ) : countPrefix l (-1) = 0 := by
  unfold countPrefix
  apply Finset.sum_eq_zero
  intro j _
  have hz : binomRat (6:ℚ) (7+j) = 0 := by
    rw [show (6:ℚ) = ((6:ℕ):ℚ) from rfl,binomRat_nat,
      Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  norm_num only at *
  rw [hz,mul_zero]

end HarmonicCounterexample.Certificate

end

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate
open scoped BigOperators

lemma binomRat_mul_succ (x : ℚ) (k : ℕ) :
    ((k:ℚ)+1)*binomRat x (k+1) = (x-k)*binomRat x k := by
  rw [binomRat]
  have hk : (k:ℚ)+1 ≠ 0 := by positivity
  field_simp

lemma shifted_binom_difference (x : ℚ) (k : ℕ) :
    binomRat (x+7) (k+1)-binomRat (x-1+7) (k+1) =
      binomRat (x+6) k := by
  rw [show x+7=(x+6)+1 by ring,show x-1+7=x+6 by ring,binomRat_difference]

lemma chargePrimitive_difference (l x : ℚ) (j : ℕ) :
    chargePrimitive l x j-chargePrimitive l (x-1) j =
      (l-2*x)^2*binomRat (x+6) (6+j) := by
  have hd0 : binomRat (x+7) (7+j)-binomRat (x-1+7) (7+j) =
      binomRat (x+6) (6+j) := by
    simpa only [show (6+j)+1=7+j by omega] using shifted_binom_difference x (6+j)
  have hd1 : binomRat (x+7) (8+j)-binomRat (x-1+7) (8+j) =
      binomRat (x+6) (7+j) := by
    simpa only [show (7+j)+1=8+j by omega] using shifted_binom_difference x (7+j)
  have hd2 : binomRat (x+7) (9+j)-binomRat (x-1+7) (9+j) =
      binomRat (x+6) (8+j) := by
    simpa only [show (8+j)+1=9+j by omega] using shifted_binom_difference x (8+j)
  have h7 : (7+(j:ℚ))*binomRat (x+6) (7+j) =
      (x-j)*binomRat (x+6) (6+j) := by
    have h := binomRat_mul_succ (x+6) (6+j)
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (6+j)+1=7+j by omega,
      show (6:ℚ)+j+1=7+j by ring,show x+6-(6+j)=x-j by ring] using h
  have h8 : (8+(j:ℚ))*binomRat (x+6) (8+j) =
      (x-j-1)*binomRat (x+6) (7+j) := by
    have h := binomRat_mul_succ (x+6) (7+j)
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (7+j)+1=8+j by omega,
      show (7:ℚ)+j+1=8+j by ring,show x+6-(7+j)=x-j-1 by ring] using h
  unfold chargePrimitive
  linear_combination (l-2*j)^2*hd0+4*(7+j)*(2*j+1-l)*hd1+
    4*(7+j)*(8+j)*hd2+4*(7+j)*h8+4*(x+j-l)*h7

lemma chargePrefix_difference (l x : ℚ) :
    chargePrefix l x-chargePrefix l (x-1) =
      (l-2*x)^2*(binomRat (x+6) 6 * binomRat (l-x+6) 6) := by
  simp only [chargePrefix,← Finset.sum_sub_distrib,← mul_sub,chargePrimitive_difference]
  rw [← reflected_vandermonde_six l x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma chargePrefix_neg_one (l : ℚ) : chargePrefix l (-1) = 0 := by
  unfold chargePrefix
  apply Finset.sum_eq_zero
  intro j _
  have hz (a : ℕ) (ha : 6 < a) : binomRat (6:ℚ) a = 0 := by
    rw [show (6:ℚ) = ((6:ℕ):ℚ) from rfl,binomRat_nat,
      Nat.choose_eq_zero_of_lt ha]
    rfl
  norm_num only [chargePrimitive]
  rw [hz (7+j) (by omega),hz (8+j) (by omega),hz (9+j) (by omega)]
  ring

/-- Exact finite prefix sum, with no asymptotic approximation. -/
lemma countPrefix_sum (l : ℚ) (b : ℕ) :
    countPrefix l b = ∑ i ∈ Finset.range (b+1),binomRat (i+6) 6*binomRat (l-i+6) 6 := by
  induction b with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,sub_zero,Finset.sum_range_one,
      countPrefix_neg_one,sub_zero,zero_sub] using countPrefix_difference l 0
  | succ b ih =>
    rw [Finset.sum_range_succ,← ih]
    have h := countPrefix_difference l (b+1)
    norm_num only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at *
    linear_combination h

lemma chargePrefix_sum (l : ℚ) (b : ℕ) :
    chargePrefix l b = ∑ i ∈ Finset.range (b+1),
      (l-2*i)^2*(binomRat (i+6) 6*binomRat (l-i+6) 6) := by
  induction b with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,sub_zero,Finset.sum_range_one,
      countPrefix_neg_one,chargePrefix_neg_one,sub_zero,zero_sub,mul_zero]
      using chargePrefix_difference l 0
  | succ b ih =>
    rw [Finset.sum_range_succ,← ih]
    have h := chargePrefix_difference l (b+1)
    norm_num only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at *
    linear_combination h

end HarmonicCounterexample.Certificate

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Curvature
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-- The endomorphism v ↦ Γ(u,v), after raising the first-kind connection.
This nine-low-rank decomposition permits exact finite-dimensional traces. -/
def connectionMatrix (J : ComplexStructure ι) (x : ι → ℝ)
    (a b c d e f : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (a*(x ⬝ᵥ u)) • 1 + a • Matrix.vecMulVec u x + b • Matrix.vecMulVec x u +
  (c*(x ⬝ᵥ u)) • Matrix.vecMulVec x x +
  (d*(x ⬝ᵥ u)) • Matrix.vecMulVec (J.matrix *ᵥ x) (J.matrix *ᵥ x) +
  (d*((J.matrix *ᵥ x) ⬝ᵥ u)) • Matrix.vecMulVec (J.matrix *ᵥ x) x +
  (e*((J.matrix *ᵥ x) ⬝ᵥ u)) • Matrix.vecMulVec x (J.matrix *ᵥ x) +
  f • Matrix.vecMulVec (J.matrix *ᵥ u) (J.matrix *ᵥ x) +
  (f*((J.matrix *ᵥ x) ⬝ᵥ u)) • J.matrix

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

/-- Cartesian Christoffel coefficients written in their invariant six-term form. -/
def connectionCoeff (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (k i j : Fin n) : ℝ :=
  a*(x i*(1:Mat n) k j+x j*(1:Mat n) k i)+b*x k*(1:Mat n) i j+
  c*x k*x i*x j+
  d*(J.matrix *ᵥ x) k*(x i*(J.matrix *ᵥ x) j+x j*(J.matrix *ᵥ x) i)+
  e*x k*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j+
  f*((J.matrix *ᵥ x) j*J.matrix k i+(J.matrix *ᵥ x) i*J.matrix k j)

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polar tensor in unnormalized Cartesian coordinates. Its radial/Hopf/
horizontal eigenvalues are respectively 1,D,A. -/
def polarTensor (J : ComplexStructure ι) (x : ι → ℝ) (A D : ℝ) : Matrix ι ι ℝ :=
  A • 1+((1-A)/(x ⬝ᵥ x)) • vecMulVec x x+
    ((D-A)/(x ⬝ᵥ x)) • vecMulVec (J.matrix *ᵥ x) (J.matrix *ᵥ x)

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

def rawPolarEntry (J : ComplexStructure (Fin n)) (A B C : Space n → ℝ)
    (x : Space n) (i j : Fin n) : ℝ :=
  A x*(1:Mat n) i j+B x*x i*x j+C x*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j

def lowerConnectionCoeff (J : ComplexStructure (Fin n)) (x : Space n)
    (B C Ad Bd Cd : ℝ) (l i j : Fin n) : ℝ :=
  (Ad/2)*(x i*(1:Mat n) j l+x j*(1:Mat n) i l-x l*(1:Mat n) i j)+
  (Bd/2)*x i*x j*x l+B*(1:Mat n) i j*x l+
  (Cd/2)*(x i*(J.matrix *ᵥ x) j*(J.matrix *ᵥ x) l+
    x j*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) l-x l*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j)+
  C*((J.matrix *ᵥ x) j*J.matrix l i+(J.matrix *ᵥ x) i*J.matrix l j)

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

def normalAlpha (S h : ℝ) : ℝ := h/S
def normalBeta (S A h : ℝ) : ℝ := (1-A*(1+h))/S
def normalGamma (S A h : ℝ) : ℝ := (A*(1+h)-1-2*h)/S^2
def normalDelta (S q p : ℝ) : ℝ := (1-q+p)/S^2
def normalEpsilon (S A q h p : ℝ) : ℝ := (A*(1+h)-A*q*(1+h+p)+2*(q-1))/S^2
def normalZeta (S q : ℝ) : ℝ := (q-1)/S

def normalizedConnectionCoeff (J : ComplexStructure (Fin n)) (x : Space n)
    (A q h p : ℝ) (k i j : Fin n) : ℝ :=
  connectionCoeff J x (normalAlpha (x ⬝ᵥ x) h) (normalBeta (x ⬝ᵥ x) A h)
    (normalGamma (x ⬝ᵥ x) A h) (normalDelta (x ⬝ᵥ x) q p)
    (normalEpsilon (x ⬝ᵥ x) A q h p) (normalZeta (x ⬝ᵥ x) q) k i j

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

def normalAlphaD (S u ud : ℝ) : ℝ := (ud-2*u)/S^2
def normalBetaD (S A u ud : ℝ) : ℝ := (-2*A*u*(1+u)-A*ud-2*(1-A*(1+u)))/S^2
def normalGammaD (S A u ud : ℝ) : ℝ := (2*A*u*(1+u)+A*ud-2*ud-4*(A*(1+u)-1-2*u))/S^3
def normalDeltaD (S q v vd : ℝ) : ℝ := (-2*q*v+vd-4*(1-q+v))/S^3
def normalEpsilonD (S A q u v ud vd : ℝ) : ℝ := (2*A*u*(1+u)+A*ud-2*A*q*(u+v)*(1+u+v)-A*q*(ud+vd)+4*q*v-4*(A*(1+u)-A*q*(1+u+v)+2*(q-1)))/S^3
def normalZetaD (S q v : ℝ) : ℝ := (2*q*v-2*(q-1))/S^2

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger

def normalTrace (N S u v : ℝ) : ℝ := ((N-1)*u+v)/S
def normalTraceD (N S u v ud vd : ℝ) : ℝ := ((N-1)*ud+vd-2*((N-1)*u+v))/S^2

def horizontalRicciNumerator (N A q u v ud : ℝ) : ℝ :=
  N-2*q-A*(ud+(N-2+(N-1)*u+v)*(1+u))
def verticalRicciNumerator (N A q u v ud vd : ℝ) : ℝ :=
  (N-2)*q^2-A*q*(ud+vd+(N-2+(N-1)*u+v)*(1+u+v))
def radialRicciNumerator (N u v ud vd : ℝ) : ℝ :=
  -((N-1)*(u+ud+u^2)+v+vd+2*u*v+v^2)

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

lemma radialRicci_shape (m b bd p pd : ℝ) (hm : m ≠ 0) :
    radialRicciNumerator (m+1) (b-p/m) p (bd-pd/m) pd =
      -m*(b+bd+b^2)-(m-1)/m*p^2 := by
  unfold radialRicciNumerator
  field_simp
  ring

lemma horizontalRicci_round (m A b bd : ℝ) :
    horizontalRicciNumerator (m+1) A 1 b 0 bd =
      (m-1)*(1-A*(1+b)^2)-A*(b+bd+b^2) := by
  unfold horizontalRicciNumerator
  ring

lemma verticalRicci_round (m A b bd : ℝ) :
    verticalRicciNumerator (m+1) A 1 b 0 bd 0 =
      horizontalRicciNumerator (m+1) A 1 b 0 bd := by
  unfold verticalRicciNumerator horizontalRicciNumerator
  ring

lemma roundRicci_nonnegative {m A b bd : ℝ}
    (hm : 1 ≤ m) (hA : 0 ≤ A) (hA1 : A ≤ 1)
    (hb : -1 ≤ b) (hb0 : b ≤ 0) (hbd : b+bd+b^2 ≤ 0) :
    0 ≤ radialRicciNumerator (m+1) b 0 bd 0 ∧
    0 ≤ horizontalRicciNumerator (m+1) A 1 b 0 bd ∧
    0 ≤ verticalRicciNumerator (m+1) A 1 b 0 bd 0 := by
  have hg : (1+b)^2 ≤ 1 := by nlinarith
  have hAg : A*(1+b)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hg hA).trans (by simpa using hA1)
  have hpos : 0 ≤ (m-1)*(1-A*(1+b)^2)-A*(b+bd+b^2) := by
    exact sub_nonneg.2 (le_trans (mul_nonpos_of_nonneg_of_nonpos hA hbd)
      (mul_nonneg (by linarith) (by linarith)))
  refine ⟨?_, ?_, ?_⟩
  · unfold radialRicciNumerator
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by linarith) hbd]
  · rwa [horizontalRicci_round]
  · rwa [verticalRicci_round, horizontalRicci_round]

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger

lemma radial_scalar_budget {m μ x C b bd p pd : ℝ}
    (hm : 1 ≤ m) (hx : 0 < x)
    (hc : 64*C^2 ≤ m*μ*x^2)
    (hb : b+bd+b^2 ≤ -μ/(64*x^10)) (hp : |p| ≤ C/x^6) :
    0 ≤ radialRicciNumerator (m+1) (b-p/m) p (bd-pd/m) pd := by
  have hm0 : 0 < m := by linarith
  rw [radialRicci_shape _ _ _ _ _ hm0.ne']
  have hp2 : p^2 ≤ C^2/x^12 := by
    have hh := (sq_le_sq₀ (abs_nonneg p) ((abs_nonneg _).trans hp)).2 hp
    simpa only [sq_abs, div_pow, ← pow_mul] using hh
  have hb2 : C^2/x^12 ≤ m*μ/(64*x^10) := by
    apply (div_le_div_iff₀ (pow_pos hx _) (by positivity : 0 < 64*x^10)).2
    have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg hx.le 10)
    nlinarith only [hh]
  have hf : (m-1)/m ≤ 1 := (div_le_one hm0).2 (by linarith)
  have hf0 : 0 ≤ (m-1)/m := div_nonneg (by linarith) hm0.le
  have hh := mul_le_mul_of_nonneg_right hf (sq_nonneg p)
  have hr := mul_le_mul_of_nonneg_left hb hm0.le
  have he : m*(-μ/(64*x^10)) = -(m*μ/(64*x^10)) := by ring
  rw [he] at hr
  nlinarith

end HarmonicCounterexample.Berger

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Profiles
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff

namespace HarmonicCounterexample.Scale

/-- The fixed cutoff is independent of all pulse data. It is zero already
on (-infty,5/2] and one on [7/2,infty), as allowed by geometry.tex. -/
def cutoff (t : ℝ) : ℝ := Real.smoothTransition (t - 5/2)

def weight (t : ℝ) : ℝ := cutoff t * (1+t)^(-5/4:ℝ)

def primitive (t : ℝ) : ℝ := ∫ u in (2:ℝ)..t, weight u

def total : ℝ := primitive 4 + 4 * (5:ℝ)^(-1/4:ℝ)

def profile (μ t : ℝ) : ℝ := Real.exp (-μ * primitive t)

def slope (μ t : ℝ) : ℝ := -μ * weight t

lemma cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma cutoff_zero {t : ℝ} (ht : t ≤ 5/2) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoff_one {t : ℝ} (ht : 7/2 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := Real.smoothTransition.nonneg _
lemma cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := Real.smoothTransition.le_one _
lemma cutoff_mono : Monotone cutoff :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h _)

lemma weight_zero {t : ℝ} (ht : t ≤ 5/2) : weight t = 0 := by
  rw [weight, cutoff_zero ht, zero_mul]

lemma weight_tail {t : ℝ} (ht : 4 ≤ t) : weight t = (1+t)^(-5/4:ℝ) := by
  rw [weight, cutoff_one (by linarith), one_mul]

lemma weight_smooth : ContDiff ℝ ∞ weight := by
  apply contDiff_iff_contDiffAt.2
  intro t
  by_cases ht : t < 5/2
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with u hu
    exact weight_zero hu.le
  · apply cutoff_smooth.contDiffAt.mul
    apply (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne
    change 1+t ≠ 0
    linarith

lemma weight_nonneg (t : ℝ) : 0 ≤ weight t := by
  by_cases ht : t ≤ 5/2
  · rw [weight_zero ht]
  · exact mul_nonneg (cutoff_nonneg t) (Real.rpow_nonneg (by linarith) _)

lemma weight_le_one (t : ℝ) : weight t ≤ 1 := by
  by_cases ht : t ≤ 5/2
  · rw [weight_zero ht]; norm_num
  · apply (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith : 0 ≤ 1+t) _)
      (cutoff_le_one t)).trans
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

lemma primitive_hasDerivAt (t : ℝ) : HasDerivAt primitive (weight t) t :=
  intervalIntegral.integral_hasDerivAt_right (weight_smooth.continuous.intervalIntegrable 2 t)
    weight_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    weight_smooth.continuous.continuousAt

lemma primitive_smooth : ContDiff ℝ ∞ primitive := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun t => (primitive_hasDerivAt t).differentiableAt, ?_⟩
  have hd : deriv primitive = weight := funext fun t => (primitive_hasDerivAt t).deriv
  rw [hd]
  exact weight_smooth

lemma primitive_zero {t : ℝ} (ht : t ≤ 2) : primitive t = 0 := by
  unfold primitive
  calc
    _ = ∫ u in (2:ℝ)..t, (0:ℝ) := intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_ge ht] at hu
      exact weight_zero (by linarith [hu.2]))
    _ = 0 := by simp

lemma primitive_nonneg (t : ℝ) : 0 ≤ primitive t := by
  rcases le_total t 2 with ht | ht
  · rw [primitive_zero ht]
  · exact intervalIntegral.integral_nonneg ht (fun u _ => weight_nonneg u)

lemma primitive_tail {t : ℝ} (ht : 4 ≤ t) :
    primitive t = total - 4 * (1+t)^(-1/4:ℝ) := by
  have hi : (∫ u in (4:ℝ)..t, weight u) =
      -4*(1+t)^(-1/4:ℝ) - (-4*(1+4)^(-1/4:ℝ)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      rw [Set.uIcc_of_le ht] at hu
      have hpos : 0 < 1+u := by linarith [hu.1]
      have hd := ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).rpow_const
        (p := (-1/4:ℝ)) (Or.inl hpos.ne')
      have hs := hd.const_mul (-4:ℝ)
      convert! hs using 1
      all_goals try with_reducible_and_instances rfl
      norm_num [weight_tail hu.1]
      ring
    · exact weight_smooth.continuous.intervalIntegrable 4 t
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (weight_smooth.continuous.intervalIntegrable 2 4)
    (weight_smooth.continuous.intervalIntegrable 4 t)
  rw [hi] at ha
  change primitive 4 + _ = primitive t at ha
  rw [← ha, total]
  norm_num
  ring

lemma total_pos : 0 < total := by
  have h := primitive_nonneg 4
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 5) (-1/4:ℝ)
  unfold total
  positivity

lemma primitive_le_total (t : ℝ) : primitive t ≤ total := by
  by_cases ht : 4 ≤ t
  · rw [primitive_tail ht]
    have hp := Real.rpow_nonneg (by linarith : 0 ≤ 1+t) (-1/4:ℝ)
    linarith
  · have hm : Monotone primitive :=
      monotone_of_hasDerivAt_nonneg (fun t => primitive_hasDerivAt t) (fun t => weight_nonneg t)
    have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 5) (-1/4:ℝ)
    have h := hm (le_of_not_ge ht)
    unfold total
    linarith

lemma primitive_limit : Tendsto primitive atTop (𝓝 total) := by
  have hp : Tendsto (fun t : ℝ => (1+t)^(-1/4:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => 1+t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp ht
  have hl := (tendsto_const_nhds (x := total)).sub
    ((tendsto_const_nhds (x := (4:ℝ))).mul hp)
  simp only [mul_zero, sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with t ht
  exact (primitive_tail ht).symm

lemma profile_smooth (μ : ℝ) : ContDiff ℝ ∞ (profile μ) :=
  (contDiff_const.mul primitive_smooth).exp

lemma profile_pos (μ t : ℝ) : 0 < profile μ t := Real.exp_pos _

lemma profile_lower {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    Real.exp (-μ * total) ≤ profile μ t := by
  apply Real.exp_le_exp.2
  exact mul_le_mul_of_nonpos_left (primitive_le_total t) (neg_nonpos.2 hμ)

lemma profile_initial {μ t : ℝ} (ht : t ≤ 2) : profile μ t = 1 := by
  simp [profile, primitive_zero ht]

lemma profile_limit (μ : ℝ) :
    Tendsto (profile μ) atTop (𝓝 (Real.exp (-μ * total))) := by
  exact Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := -μ)).mul primitive_limit)

lemma slope_nonpos {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) : slope μ t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ) (weight_nonneg t)

lemma slope_lower {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1/4) (t : ℝ) :
    -(1/4:ℝ) ≤ slope μ t := by
  have h := mul_le_mul_of_nonneg_left (weight_le_one t) hμ
  unfold slope
  nlinarith

end HarmonicCounterexample.Scale

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff

namespace HarmonicCounterexample.Scale

lemma weight_deriv {t : ℝ} (ht : 2 < t) :
    deriv weight t = deriv cutoff t * (1+t)^(-5/4:ℝ) +
      cutoff t * ((-5/4:ℝ) * (1+t)^(-5/4:ℝ) / (1+t)) := by
  have hp : 0 < 1+t := by linarith
  have hd := (cutoff_smooth.differentiable (by simp)).differentiableAt.hasDerivAt.mul
    (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).rpow_const
      (p := (-5/4:ℝ)) (Or.inl hp.ne'))
  have he := hd.deriv
  change deriv weight t = _ at he
  rw [he]
  simp only [Pi.add_apply, id_eq, zero_add]
  rw [Real.rpow_sub_one hp.ne']
  ring

lemma slope_deriv (μ t : ℝ) : deriv (slope μ) t = -μ * deriv weight t := by
  exact ((weight_smooth.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul (-μ)).deriv

lemma slope_deriv_bound {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 2 < t) :
    deriv (slope μ) t ≤ -(5:ℝ) / (4*(1+t)) * slope μ t := by
  rw [slope_deriv, weight_deriv ht]
  have hp : 0 ≤ (1+t)^(-5/4:ℝ) := Real.rpow_nonneg (by linarith) _
  have hc : 0 ≤ deriv cutoff t := cutoff_mono.deriv_nonneg
  have hh : 0 ≤ μ * (deriv cutoff t * (1+t)^(-5/4:ℝ)) := by positivity
  unfold slope weight
  have he : -μ * (deriv cutoff t * (1+t)^(-5/4:ℝ) +
      cutoff t * ((-5/4:ℝ) * (1+t)^(-5/4:ℝ) / (1+t))) =
      -(5:ℝ) / (4*(1+t)) * (-μ * (cutoff t * (1+t)^(-5/4:ℝ))) -
      μ * (deriv cutoff t * (1+t)^(-5/4:ℝ)) := by
        field_simp
        ring
  rw [he]
  linarith

lemma slope_tail {μ t : ℝ} (ht : 4 ≤ t) :
    slope μ t = -μ*(1+t)^(-5/4:ℝ) := by rw [slope, weight_tail ht]

/-- Every requested subunit endpoint sufficiently close to one is attained
by the same fixed cutoff, before any control family is specified. -/
theorem choose_scale {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hclose : Real.exp (-total/4) ≤ a) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1/4 ∧
      Tendsto (profile μ) atTop (𝓝 a) ∧ Real.exp (-μ*total) = a := by
  let μ := -Real.log a / total
  have hμ : 0 < μ := div_pos (neg_pos.2 (Real.log_neg ha ha1)) total_pos
  have he : -μ * total = Real.log a := by
    dsimp [μ]
    field_simp [total_pos.ne']
  have he' : Real.exp (-μ*total) = a := by rw [he, Real.exp_log ha]
  have hlog : -total/4 ≤ Real.log a := by
    rw [← Real.exp_le_exp, Real.exp_log ha]
    exact hclose
  have hm : μ ≤ 1/4 := (div_le_iff₀ total_pos).2 (by linarith)
  refine ⟨μ, hμ, hm, ?_, he'⟩
  simpa only [he'] using profile_limit μ

end HarmonicCounterexample.Scale

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff

namespace HarmonicCounterexample.Scale

lemma radial_tail_margin {μ t : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1/4) (ht : 4 ≤ t) :
    slope μ t + deriv (slope μ) t + slope μ t ^ 2 ≤
      -(μ/2)*(1+t)^(-5/4:ℝ) := by
  have hb := slope_lower hμ hμ1 t
  have hb0 := slope_nonpos hμ t
  have hd := slope_deriv_bound hμ (by linarith : 2 < t)
  have hden : 0 < 4*(1+t) := by linarith
  have hquot : (5:ℝ)/(4*(1+t)) ≤ 1/4 := by
    apply (div_le_div_iff₀ hden (by norm_num : (0:ℝ)<4)).2
    linarith
  have hfac : (1:ℝ)/2 ≤ 1-(5:ℝ)/(4*(1+t))+slope μ t := by linarith
  have hm := mul_le_mul_of_nonpos_left hfac hb0
  have he := slope_tail (μ := μ) ht
  simp only [neg_div] at hd
  nlinarith

lemma slope_limit (μ : ℝ) : Tendsto (slope μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/4)).comp ht
  have hh := hp.const_mul (-μ)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with t ht
  simpa only [Function.comp_def, neg_div] using (slope_tail (μ := μ) ht).symm

lemma slope_deriv_tail {μ t : ℝ} (ht : 4 ≤ t) :
    deriv (slope μ) t = (5*μ/4)*(1+t)^(-5/4:ℝ)/(1+t) := by
  have he : slope μ =ᶠ[𝓝 t] fun u => -μ*(1+u)^(-5/4:ℝ) := by
    filter_upwards [eventually_gt_nhds (show 7/2 < t by linarith)] with u hu
    simp only [slope, weight, cutoff_one hu.le, one_mul]
  rw [he.deriv_eq]
  have hp : 0 < 1+t := by linarith
  have hd := (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).rpow_const
    (p := (-5/4:ℝ)) (Or.inl hp.ne')).const_mul (-μ)
  change HasDerivAt (fun u => -μ*(1+u)^(-5/4:ℝ)) _ t at hd
  rw [hd.deriv]
  simp only [Pi.add_apply, id_eq, zero_add]
  rw [Real.rpow_sub_one hp.ne']
  ring

lemma slope_deriv_limit (μ : ℝ) : Tendsto (deriv (slope μ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/4)).comp ht
  have hi := tendsto_inv_atTop_zero.comp ht
  have hh := (hp.const_mul (5*μ/4)).mul hi
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with t ht
  simpa only [Function.comp_def, neg_div, div_eq_mul_inv, neg_mul] using
    (slope_deriv_tail (μ := μ) ht).symm

end HarmonicCounterexample.Scale

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

lemma bounded_of_zero_outside {f : ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ t, t ∉ Set.Icc (0:ℝ) 1 → f t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf.abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · exact (hC (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  · rw [hz t ht, abs_zero]
    exact le_max_right _ _

end HarmonicCounterexample.Pulses

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

/-- Half the logarithmic derivative of the volume-normalized Berger anisotropy. -/
def logSlope (q : ℝ → ℝ) (t : ℝ) : ℝ := deriv q t / (2*q t)

lemma logSlope_deriv {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {t : ℝ} (hp : q t ≠ 0) :
    deriv (logSlope q) t = deriv (deriv q) t/(2*q t) - (deriv q t)^2/(2*(q t)^2) := by
  have hq1 := (hq.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt
  have hq2 := ((contDiff_infty_iff_deriv.1 hq).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt
  have hh := hq2.div (hq1.const_mul 2) (mul_ne_zero (by norm_num) hp)
  change HasDerivAt (logSlope q) _ t at hh
  rw [hh.deriv]
  field_simp

lemma logSlope_bound {q : ℝ → ℝ} {t P C : ℝ} (hq : 1/2 ≤ q t)
    (hd : |deriv q t| ≤ C/P) : |logSlope q t| ≤ C/P := by
  have hq0 : 0 < q t := by linarith
  rw [logSlope, abs_div, abs_of_pos (mul_pos (by norm_num) hq0)]
  exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*q t)).trans hd

lemma logSlope_deriv_bound {q : ℝ → ℝ} (hs : ContDiff ℝ ∞ q)
    {t P C1 C2 : ℝ} (hq : 1/2 ≤ q t)
    (hd1 : |deriv q t| ≤ C1/P) (hd2 : |deriv (deriv q) t| ≤ C2/P^2) :
    |deriv (logSlope q) t| ≤ (C2+2*C1^2)/P^2 := by
  have hq0 : 0 < q t := by linarith
  have hsq : (deriv q t)^2 ≤ (C1/P)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (deriv q t)) ((abs_nonneg _).trans hd1)).2 hd1
    simpa only [sq_abs] using hh
  have hfirst : |deriv (deriv q) t/(2*q t)| ≤ C2/P^2 := by
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hq0)]
    exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*q t)).trans hd2
  have hsecond : |(deriv q t)^2/(2*(q t)^2)| ≤ 2*(C1/P)^2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    calc
      _ ≤ (deriv q t)^2/(1/2) := div_le_div_of_nonneg_left (sq_nonneg _)
        (by norm_num) (by nlinarith [sq_nonneg (q t-1/2)])
      _ ≤ 2*(C1/P)^2 := by nlinarith
  rw [logSlope_deriv hs hq0.ne']
  calc
    _ ≤ |deriv (deriv q) t/(2*q t)| + |(deriv q t)^2/(2*(q t)^2)| := abs_sub _ _
    _ ≤ C2/P^2+2*(C1/P)^2 := add_le_add hfirst hsecond
    _ = _ := by ring

end HarmonicCounterexample.Pulses

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Schedule

lemma time_succ_upper (j : ℕ) : time (j+1) ≤ 15*(j+1:ℝ)^8 := by
  have hj : (1:ℝ) ≤ j+1 := by have h := Nat.cast_nonneg (α := ℝ) j; linarith
  have hpow : (1:ℝ) ≤ (j+1:ℝ)^8 := one_le_pow₀ hj
  have hsum : (∑ i ∈ Finset.range (j+1), (dwell i+4*pulse i)) ≤
      (j+1:ℝ)*(5*(j+1:ℝ)^7) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (j+1), 5*(j+1:ℝ)^7 := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : (i+1:ℝ) ≤ j+1 := by exact_mod_cast (Nat.succ_le_iff.2 (Finset.mem_range.1 hi))
        have hp7 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ i+1) hij 7
        have hp6 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ i+1) hij 6
        have hp67 := pow_le_pow_right₀ hj (by omega : 6 ≤ 7)
        dsimp [dwell, pulse]
        nlinarith
      _ = _ := by simp
  unfold time
  have he : (j+1:ℝ)*(5*(j+1:ℝ)^7) = 5*(j+1:ℝ)^8 := by ring
  rw [he] at hsum
  linarith

lemma period_weight_bound {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (hjt : t ≤ time (j+1)) :
    (1+t)^(5/4:ℝ) ≤ 32*(j+1:ℝ)^10 := by
  have hx : 0 ≤ (j+1:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ (j+1:ℝ)^8 := one_le_pow₀ (by have h := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hb := time_succ_upper j
  have he : (16*(j+1:ℝ)^8)^(5/4:ℝ) = 32*(j+1:ℝ)^10 := by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hx _)]
    have h16 : (16:ℝ)^(5/4:ℝ) = 32 := by
      rw [show (16:ℝ) = 2^4 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    have hjp : ((j+1:ℝ)^8)^(5/4:ℝ) = (j+1:ℝ)^10 := by
      rw [← Real.rpow_natCast_mul hx]
      norm_num
    rw [h16, hjp]
  rw [← he]
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

end HarmonicCounterexample.Schedule

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Berger
open Schedule

lemma scale_margin_on_period {μ t : ℝ} {j : ℕ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1/4) (ht : t ∈ Set.Icc (time j) (time (j+1))) :
    Scale.slope μ t + deriv (Scale.slope μ) t + Scale.slope μ t ^ 2 ≤
      -μ/(64*(j+1:ℝ)^10) := by
  have hj : 10 ≤ time j := by
    unfold time
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      add_nonneg (Pulses.dwell_pos i).le (mul_nonneg (by norm_num) (Pulses.pulse_pos i).le))
  have ht0 : 0 < 1+t := by linarith [ht.1]
  have hm := Scale.radial_tail_margin hμ hμ1 (show 4 ≤ t by linarith [ht.1])
  have hw := period_weight_bound (show 0 ≤ t by linarith [ht.1]) ht.2
  have hi : 1/(32*(j+1:ℝ)^10) ≤ (1+t)^(-5/4:ℝ) := by
    rw [show (-5/4:ℝ) = -(5/4:ℝ) by ring, Real.rpow_neg ht0.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht0 _) hw
  have hh := mul_le_mul_of_nonpos_left hi (show -(μ/2) ≤ 0 by linarith)
  have he : -(μ/2)*(1/(32*(j+1:ℝ)^10)) = -μ/(64*(j+1:ℝ)^10) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  exact hm.trans (he ▸ hh)

/-- A single late index absorbs the entire radial curvature cost uniformly in
all subsequent controls satisfying the fixed derivative bound. -/
theorem radial_budget_index {m μ C : ℝ} (hm : 1 ≤ m) (hμ : 0 < μ) :
    ∃ J : ℕ, ∀ j ≥ J, 64*C^2 ≤ m*μ*(j+1:ℝ)^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (64*C^2/(m*μ))
  refine ⟨J, fun j hj => ?_⟩
  have hpos : 0 < m*μ := mul_pos (by linarith) hμ
  have hcast : (J:ℝ) ≤ j := by exact_mod_cast hj
  have hlarge : 64*C^2 ≤ m*μ*(j+1:ℝ) := by
    have hdiv : 64*C^2/(m*μ) ≤ j+1 := by linarith
    have hh := (div_le_iff₀ hpos).1 hdiv
    nlinarith only [hh]
  have hpow : (j+1:ℝ) ≤ (j+1:ℝ)^2 := by
    have hn := Nat.cast_nonneg (α := ℝ) j
    nlinarith
  exact hlarge.trans (mul_le_mul_of_nonneg_left hpow hpos.le)

theorem radialRicci_of_pulse_budget {m μ C : ℝ} (hm : 1 ≤ m)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1/4) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ (q : ℝ → ℝ) (t : ℝ),
      1/2 ≤ q t → |deriv q t| ≤ C/pulse j →
      t ∈ Set.Icc (time j) (time (j+1)) →
      0 ≤ radialRicciNumerator (m+1)
        (Scale.slope μ t-Pulses.logSlope q t/m) (Pulses.logSlope q t)
        (deriv (Scale.slope μ) t-deriv (Pulses.logSlope q) t/m)
        (deriv (Pulses.logSlope q) t) := by
  obtain ⟨J,hJ⟩ := radial_budget_index (C := C) hm hμ
  refine ⟨J, fun j hj q t hq hd ht => ?_⟩
  apply radial_scalar_budget hm (by positivity : 0 < (j+1:ℝ)) (hJ j hj)
    (scale_margin_on_period hμ.le hμ1 ht)
  exact Pulses.logSlope_bound hq hd

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Berger

/-- The two tangent Ricci eigenvalues as continuous functions of the six scalar
profile jets. The harmless positive clamp is inactive wherever q≥1/2. -/
def tangentH (m : ℝ) (X : Fin 6 → ℝ) : ℝ :=
  horizontalRicciNumerator (m+1) (X 0 ^ 2 * (max (X 1) (1/4))^(-1/m))
    (X 1) (X 2-X 4/m) (X 4) (X 3-X 5/m)
def tangentV (m : ℝ) (X : Fin 6 → ℝ) : ℝ :=
  verticalRicciNumerator (m+1) (X 0 ^ 2 * (max (X 1) (1/4))^(-1/m))
    (X 1) (X 2-X 4/m) (X 4) (X 3-X 5/m) (X 5)

lemma tangentH_continuous (m : ℝ) : Continuous (tangentH m) := by
  have hp : Continuous (fun X : Fin 6 → ℝ => (max (X 1) (1/4))^(-1/m)) :=
    ((continuous_apply 1).max continuous_const).rpow_const
      (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))))
  unfold tangentH horizontalRicciNumerator
  fun_prop

lemma tangentV_continuous (m : ℝ) : Continuous (tangentV m) := by
  have hp : Continuous (fun X : Fin 6 → ℝ => (max (X 1) (1/4))^(-1/m)) :=
    ((continuous_apply 1).max continuous_const).rpow_const
      (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))))
  unfold tangentV verticalRicciNumerator
  fun_prop

def staticJet (a q : ℝ) : Fin 6 → ℝ := ![a,q,0,0,0,0]

lemma staticJet_continuous (a : ℝ) : Continuous (staticJet a) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [staticJet] <;> fun_prop

lemma staticH {m a q : ℝ} (hq : 1 ≤ q) :
    tangentH m (staticJet a q) = m+1-2*q-(m-1)*a^2*q^(-1/m) := by
  simp [tangentH, staticJet, horizontalRicciNumerator]
  rw [max_eq_left (by linarith : (4:ℝ)⁻¹ ≤ q)]
  ring

lemma staticV {m a q : ℝ} (hq : 1 ≤ q) :
    tangentV m (staticJet a q) = (m-1)*q*(q-a^2*q^(-1/m)) := by
  simp [tangentV, staticJet, verticalRicciNumerator]
  rw [max_eq_left (by linarith : (4:ℝ)⁻¹ ≤ q)]
  ring

/-- The strict link margin yields a uniform open neighborhood of positive
horizontal and vertical Ricci jets along the ENTIRE compact Berger segment. -/
theorem tangent_budget_tube {m a qstar : ℝ}
    (hH : ∀ q ∈ Set.Icc 1 qstar, 0 < m+1-2*q-(m-1)*a^2*q^(-1/m))
    (hV : ∀ q ∈ Set.Icc 1 qstar, 0 < (m-1)*q*(q-a^2*q^(-1/m))) :
    ∃ δ > 0, ∀ (X : Fin 6 → ℝ) (q : ℝ), q ∈ Set.Icc 1 qstar →
      dist X (staticJet a q) < δ → 0 < tangentH m X ∧ 0 < tangentV m X := by
  let K := staticJet a '' Set.Icc 1 qstar
  let U := {X | 0 < tangentH m X} ∩ {X | 0 < tangentV m X}
  have hK : IsCompact K := isCompact_Icc.image (staticJet_continuous a)
  have hU : IsOpen U := (isOpen_lt continuous_const (tangentH_continuous m)).inter
    (isOpen_lt continuous_const (tangentV_continuous m))
  have hKU : K ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    change 0 < tangentH m (staticJet a q) ∧ 0 < tangentV m (staticJet a q)
    rw [staticH hq.1, staticV hq.1]
    exact ⟨hH q hq, hV q hq⟩
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ,hδ,fun X q hq hd => hsub ?_⟩
  exact Metric.mem_thickening_iff.2 ⟨staticJet a q,⟨q,hq,rfl⟩,hd⟩

/-- Positivity of the vertical static margin follows directly from a<1. -/
lemma static_vertical_margin {m a q : ℝ} (hm : 1 < m) (ha : a^2 < 1) (hq : 1 ≤ q) :
    0 < (m-1)*q*(q-a^2*q^(-1/m)) := by
  have hqp : 0 < q := by linarith
  have hexp : -1/m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have hr : q^(-1/m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq hexp
  have hprod : a^2*q^(-1/m) < 1 :=
    (mul_le_mul_of_nonneg_left hr (sq_nonneg a)).trans_lt (by simpa using ha)
  exact mul_pos (mul_pos (by linarith) hqp) (by linarith)

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Berger

theorem tangent_budget_coordinates {m a qstar : ℝ}
    (hH : ∀ q ∈ Set.Icc 1 qstar, 0 < m+1-2*q-(m-1)*a^2*q^(-1/m))
    (hV : ∀ q ∈ Set.Icc 1 qstar, 0 < (m-1)*q*(q-a^2*q^(-1/m))) :
    ∃ δ > 0, ∀ (a' q b bd p pd q0 : ℝ), q0 ∈ Set.Icc 1 qstar →
      1/2 ≤ q → |a'-a| < δ → |q-q0| < δ →
      |b| < δ → |bd| < δ → |p| < δ → |pd| < δ →
      0 < horizontalRicciNumerator (m+1) (a'^2*q^(-1/m)) q (b-p/m) p (bd-pd/m) ∧
      0 < verticalRicciNumerator (m+1) (a'^2*q^(-1/m)) q (b-p/m) p (bd-pd/m) pd := by
  obtain ⟨δ,hδ,hh⟩ := tangent_budget_tube hH hV
  refine ⟨δ,hδ,fun a' q b bd p pd q0 hq0 hq ha hdq hb hbd hp hpd => ?_⟩
  have hd : dist ![a',q,b,bd,p,pd] (staticJet a q0) < δ := by
    apply (dist_pi_lt_iff hδ).2
    intro i
    fin_cases i
    · simpa [staticJet, Real.dist_eq] using ha
    · simpa [staticJet, Real.dist_eq] using hdq
    · simpa [staticJet, Real.dist_eq] using hb
    · simpa [staticJet, Real.dist_eq] using hbd
    · simpa [staticJet, Real.dist_eq] using hp
    · simpa [staticJet, Real.dist_eq] using hpd
  have he := hh ![a',q,b,bd,p,pd] q0 hq0 hd
  dsimp [tangentH, tangentV] at he
  rw [max_eq_left (by linarith : (1:ℝ)/4 ≤ q)] at he
  exact he

/-- Any anisotropy in an epsilon enlargement of the closed dwell segment is
within epsilon of an actual point of that segment. -/
lemma clamp_segment {qstar q ε : ℝ} (hqstar : 1 ≤ qstar)
    (hlo : 1-ε ≤ q) (hhi : q ≤ qstar+ε) (he : 0 ≤ ε) :
    ∃ q0 ∈ Set.Icc 1 qstar, |q-q0| ≤ ε := by
  by_cases hq : q < 1
  · exact ⟨1,⟨le_rfl,hqstar⟩,by rw [abs_of_nonpos (by linarith : q-1 ≤ 0)]; linarith⟩
  · by_cases hq' : q ≤ qstar
    · exact ⟨q,⟨le_of_not_gt hq,hq'⟩,by simpa using he⟩
    · exact ⟨qstar,⟨hqstar,le_rfl⟩,by rw [abs_of_nonneg (by linarith : 0 ≤ q-qstar)]; linarith⟩

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Schedule

lemma pulse_reciprocal_limit (C : ℝ) :
    Tendsto (fun j => C/pulse j) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
    (tendsto_inv_atTop_zero.comp pulse_atTop_limit).const_mul C

lemma pulse_reciprocal_square_limit (C : ℝ) :
    Tendsto (fun j => C/(pulse j)^2) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, Function.comp_apply, inv_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
    ((tendsto_inv_atTop_zero.comp pulse_atTop_limit).pow 2).const_mul C

end HarmonicCounterexample.Schedule

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Berger
open Schedule

/-- Uniform tangent curvature budget, independent of the later control sequence.
All hypotheses concerning q are the bounds already proved for the actual pulse
profile; the smallness index is produced from the fixed scale and fixed family. -/
theorem tangentRicci_of_pulse_budget {m a μ qstar M C1 C2 : ℝ}
    (hM : 0 ≤ M) (hqstar : 1 ≤ qstar)
    (ha : Tendsto (Scale.profile μ) atTop (𝓝 a))
    (hH : ∀ q ∈ Set.Icc 1 qstar, 0 < m+1-2*q-(m-1)*a^2*q^(-1/m))
    (hV : ∀ q ∈ Set.Icc 1 qstar, 0 < (m-1)*q*(q-a^2*q^(-1/m))) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ (q : ℝ → ℝ) (t : ℝ),
      ContDiff ℝ ∞ q → 1/2 ≤ q t →
      1-M/pulse j ≤ q t → q t ≤ qstar+M/pulse j →
      |deriv q t| ≤ C1/pulse j → |deriv (deriv q) t| ≤ C2/(pulse j)^2 →
      time j ≤ t →
      0 < horizontalRicciNumerator (m+1)
        ((Scale.profile μ t)^2*(q t)^(-1/m)) (q t)
        (Scale.slope μ t-Pulses.logSlope q t/m) (Pulses.logSlope q t)
        (deriv (Scale.slope μ) t-deriv (Pulses.logSlope q) t/m) ∧
      0 < verticalRicciNumerator (m+1)
        ((Scale.profile μ t)^2*(q t)^(-1/m)) (q t)
        (Scale.slope μ t-Pulses.logSlope q t/m) (Pulses.logSlope q t)
        (deriv (Scale.slope μ) t-deriv (Pulses.logSlope q) t/m)
        (deriv (Pulses.logSlope q) t) := by
  obtain ⟨δ,hδ,hδgood⟩ := tangent_budget_coordinates hH hV
  have hscale : ∀ᶠ t in atTop,
      |Scale.profile μ t-a| < δ ∧ |Scale.slope μ t| < δ ∧ |deriv (Scale.slope μ) t| < δ := by
    have h1 := ha.eventually (Metric.ball_mem_nhds a hδ)
    have h2 := (Scale.slope_limit μ).eventually (Metric.ball_mem_nhds 0 hδ)
    have h3 := (Scale.slope_deriv_limit μ).eventually (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [h1,h2,h3] with t ht1 ht2 ht3
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using And.intro ht1 (And.intro ht2 ht3)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hscale
  have hjlarge : ∀ᶠ j in atTop, T ≤ time j ∧ M/pulse j < δ ∧
      C1/pulse j < δ ∧ (C2+2*C1^2)/(pulse j)^2 < δ := by
    filter_upwards [time_atTop.eventually (eventually_ge_atTop T),
      (pulse_reciprocal_limit M).eventually (eventually_lt_nhds hδ),
      (pulse_reciprocal_limit C1).eventually (eventually_lt_nhds hδ),
      (pulse_reciprocal_square_limit (C2+2*C1^2)).eventually (eventually_lt_nhds hδ)] with j ht h0 h1 h2
    exact ⟨ht,h0,h1,h2⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hjlarge
  refine ⟨J,fun j hj q t hqs hq hlo hhi hd1 hd2 ht => ?_⟩
  rcases hJ j hj with ⟨htime,h0,h1,h2⟩
  obtain ⟨q0,hq0,hqdist⟩ := clamp_segment hqstar hlo hhi (div_nonneg hM (Pulses.pulse_pos j).le)
  rcases hT t (htime.trans ht) with ⟨hat,hbt,hbdt⟩
  exact hδgood _ _ _ _ _ _ _ hq0 hq hat (hqdist.trans_lt h0) hbt hbdt
    ((Pulses.logSlope_bound hq hd1).trans_lt h1)
    ((Pulses.logSlope_deriv_bound hqs hq hd1 hd2).trans_lt h2)

end HarmonicCounterexample.Berger

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_StreamData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped Topology ContDiff BigOperators
variable {n : ℕ}

lemma scalarPacket_smooth (a : Fin n → ℝ) : ContDiff ℝ ∞ (unitPacketScalar a) := by
  unfold unitPacketScalar packetScalar
  exact contDiff_const.mul (ContDiff.sum (fun i _ => contDiff_const.mul
    ((bump_smooth i).comp (contDiff_const.mul contDiff_id))))

lemma scalarPacket_before (a : Fin n → ℝ) {t : ℝ} (ht : duration n*t < 1) : unitPacketScalar a t=0 := by
  unfold unitPacketScalar packetScalar
  have h : ∑ i : Fin n,a i*bump i (duration n*t)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [bump_zero_before (by have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _;linarith),mul_zero]
  rw [h,mul_zero]

lemma scalarPacket_after (a : Fin n → ℝ) {t : ℝ} (ht : 2*(n:ℝ) < duration n*t) : unitPacketScalar a t=0 := by
  unfold unitPacketScalar packetScalar
  have h : ∑ i : Fin n,a i*bump i (duration n*t)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    rw [bump_zero_after (by linarith),mul_zero]
  rw [h,mul_zero]

lemma scalarPacket_zero_before (a : Fin n → ℝ) {t : ℝ} (ht : t ≤ 0) : unitPacketScalar a t=0 :=
  scalarPacket_before a (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (duration_pos n).le ht) (by norm_num))

lemma scalarPacket_zero_after (a : Fin n → ℝ) {t : ℝ} (ht : 1 ≤ t) : unitPacketScalar a t=0 := by
  apply scalarPacket_after a
  have h : duration n ≤ duration n*t := by simpa using mul_le_mul_of_nonneg_left ht (duration_pos n).le
  dsimp [duration] at h ⊢ <;> linarith

/-- The ONE genuine smooth scalar anisotropy attached to an infinite stream. -/
def scalar (s : ℕ → Fin n → ℝ) (qstar : ℝ) (j0 : ℕ) : ℝ → ℝ :=
  Pulses.profile (fun j => unitPacketScalar (s j)) qstar j0

lemma scalar_smooth (s : ℕ → Fin n → ℝ) (qstar : ℝ) (j0 : ℕ) : ContDiff ℝ ∞ (scalar s qstar j0) :=
  Pulses.profile_smooth (fun j => scalarPacket_smooth (s j)) (fun j _ h => scalarPacket_zero_before (s j) h) qstar j0

lemma scalar_initial (s : ℕ → Fin n → ℝ) {qstar t : ℝ} {j0 : ℕ} (ht : t ≤ time j0) : scalar s qstar j0 t=1 :=
  Pulses.profile_initial (fun j _ h => scalarPacket_zero_before (s j) h) ht

lemma scalar_pulse (s : ℕ → Fin n → ℝ) {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j ≤ t) (hhi : t ≤ time j+pulse j) :
    scalar s qstar j0 t=1+(pulse j)⁻¹*unitPacketScalar (s j) ((t-time j)/pulse j) :=
  Pulses.profile_pulse (fun j _ h => scalarPacket_zero_before (s j) h)
    (fun j _ h => scalarPacket_zero_after (s j) h) hj hlo hhi

lemma scalar_rest (s : ℕ → Fin n → ℝ) {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j+3*pulse j+dwell j ≤ t) (hhi : t ≤ time (j+1)) : scalar s qstar j0 t=1 :=
  Pulses.profile_rest (fun j _ h => scalarPacket_zero_before (s j) h)
    (fun j _ h => scalarPacket_zero_after (s j) h) hj hlo hhi

/-- Open round collar at the START of every pulse, including the FIRST one. -/
lemma scalar_start_collar (s : ℕ → Fin n → ℝ) (qstar : ℝ) {j0 j : ℕ} (hj : j0 ≤ j) :
    ∀ᶠ t in 𝓝 (time j),scalar s qstar j0 t=1 := by
  have hb : ∀ᶠ t in 𝓝 (time j),duration n*((t-time j)/pulse j)<1 :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).continuousAt.eventually_lt
      continuousAt_const (by simp))
  have he : ∀ᶠ t in 𝓝 (time j),t<time j+pulse j := eventually_lt_nhds (by linarith [pulse_pos j])
  have hl : ∀ᶠ t in 𝓝 (time j),t ≤ time j → scalar s qstar j0 t=1 := by
    by_cases h0 : j=j0
    · subst j;exact Filter.Eventually.of_forall (fun t ht => scalar_initial s ht)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hk : j0 ≤ k := by omega
      have hgap : time k+3*pulse k+dwell k < time (k+1) := by rw [time_succ];linarith [pulse_pos k]
      filter_upwards [eventually_gt_nhds hgap] with t ht ht'
      exact scalar_rest s hk ht.le ht'
  filter_upwards [hb,he,hl] with t ht he hl
  by_cases h : t ≤ time j
  · exact hl h
  · rw [scalar_pulse s hj (le_of_not_ge h) he.le,scalarPacket_before (s j) ht,mul_zero,add_zero]

/-- Open round collar at the END of every pulse. The next ramp starts only
AFTER this collar, so changing back to the dwell angular structure is smooth. -/
lemma scalar_end_collar (s : ℕ → Fin n → ℝ) (qstar : ℝ) {j0 j : ℕ} (hj : j0 ≤ j) :
    ∀ᶠ t in 𝓝 (time j+pulse j),scalar s qstar j0 t=1 := by
  have hb : ∀ᶠ t in 𝓝 (time j+pulse j),2*(n:ℝ)<duration n*((t-time j)/pulse j) :=
    (continuousAt_const.eventually_lt
      ((continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).continuousAt)
      (by rw [add_sub_cancel_left,div_self (ne_of_gt (pulse_pos j)),mul_one];simp [duration]))
  have hlo : ∀ᶠ t in 𝓝 (time j+pulse j),time j<t := eventually_gt_nhds (by linarith [pulse_pos j])
  have hhi : ∀ᶠ t in 𝓝 (time j+pulse j),t<time j+pulse j+pulse j/4 :=
    eventually_lt_nhds (by linarith [pulse_pos j])
  filter_upwards [hb,hlo,hhi] with t hb hlo hhi
  rw [scalar,Pulses.profile_period (fun j _ h => scalarPacket_zero_before (s j) h)
    (fun j _ h => scalarPacket_zero_after (s j) h) hj hlo.le (by rw [time_succ];linarith [pulse_pos j,dwell_pos j]),
    Pulses.increment,scalarPacket_after (s j) hb,mul_zero,zero_add,
    window,ramp_zero ((div_le_iff₀ (pulse_pos j)).2 (by linarith)),
    ramp_zero ((div_le_iff₀ (pulse_pos j)).2 (by linarith [pulse_pos j,dwell_pos j]))]
  ring
end HarmonicCounterexample.AngularStream

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped Topology ContDiff BigOperators
variable {n : ℕ}

def scalarShape (i : Fin n) (t : ℝ) : ℝ := duration n*bump i (duration n*t)

lemma scalarShape_smooth (i : Fin n) : ContDiff ℝ ∞ (scalarShape i) :=
  contDiff_const.mul ((bump_smooth i).comp (contDiff_const.mul contDiff_id))

lemma scalarShape_local_zero (i : Fin n) {t : ℝ} (ht : t ∉ Icc (0:ℝ) 1) :
    scalarShape i =ᶠ[𝓝 t] fun _ => 0 := by
  by_cases h : t<0
  · filter_upwards [eventually_lt_nhds h] with u hu
    unfold scalarShape
    have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have hh := mul_neg_of_pos_of_neg (duration_pos n) hu
    rw [bump_zero_before (by linarith),mul_zero]
  · have h' : 1<t := by simp only [mem_Icc,not_and_or,not_le] at ht;rcases ht with ht|ht <;> linarith
    filter_upwards [eventually_gt_nhds h'] with u hu
    unfold scalarShape
    have hi : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have hh : duration n < duration n*u := by nlinarith [duration_pos n]
    rw [bump_zero_after (by dsimp [duration] at * <;> linarith),mul_zero]

lemma scalarShape_two_bound (i : Fin n) : ∃ C : ℝ,0 ≤ C ∧
    ∀ t,|deriv (deriv (scalarShape i)) t| ≤ C := by
  have hs := (contDiff_infty_iff_deriv.1 (scalarShape_smooth i)).2
  apply bounded_of_zero_outside (contDiff_infty_iff_deriv.1 hs).2.continuous
  intro t ht
  have h := (scalarShape_local_zero i ht).deriv
  have h' := h.deriv_eq
  simpa using h'

lemma scalarPacket_as_sum (a : Fin n → ℝ) : unitPacketScalar a=fun t => ∑ i,a i*scalarShape i t := by
  funext t
  simp only [unitPacketScalar,packetScalar,scalarShape,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _;ring

lemma scalarPacket_deriv (a : Fin n → ℝ) : deriv (unitPacketScalar a)=
    fun t => ∑ i,a i*deriv (scalarShape i) t := by
  funext t
  rw [scalarPacket_as_sum]
  exact (HasDerivAt.fun_sum (fun i _ => (((scalarShape_smooth i).differentiable (by simp)) t).hasDerivAt.const_mul (a i))).deriv

lemma scalarPacket_deriv_two (a : Fin n → ℝ) : deriv (deriv (unitPacketScalar a))=
    fun t => ∑ i,a i*deriv (deriv (scalarShape i)) t := by
  funext t
  rw [scalarPacket_deriv]
  exact (HasDerivAt.fun_sum (fun i _ => (((contDiff_infty_iff_deriv.1 (scalarShape_smooth i)).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) t).hasDerivAt.const_mul (a i))).deriv

/-- The second time jet is uniformly bounded on the same fixed amplitude box.
This constant is chosen before the entire infinite history. -/
theorem scalarPacket_two_uniform_bound (n : ℕ) : ∃ C : ℝ,0 ≤ C ∧
    ∀ (a : Fin n → ℝ) (M : ℝ),0 ≤ M → (∀ i,|a i| ≤ M) →
      ∀ t,|deriv (deriv (unitPacketScalar a)) t| ≤ C*M := by
  classical
  choose C hC hb using fun i : Fin n => scalarShape_two_bound i
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _ => hC i),fun a M hM ha t => ?_⟩
  rw [scalarPacket_deriv_two]
  calc
    _ ≤ ∑ i : Fin n,|a i*deriv (deriv (scalarShape i)) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n,C i*M := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul,mul_comm (C i) M]
      exact mul_le_mul (ha i) (hb i t) (abs_nonneg _) hM)
    _ = _ := by rw [Finset.sum_mul]

lemma scalarPacket_deriv_eq (a : Fin n → ℝ) (t : ℝ) :
    deriv (unitPacketScalar a) t=unitPacketScalarD a t := by
  have h : HasDerivAt (packetScalar a) (packetScalarD a (duration n*t)) (duration n*t) :=
    HasDerivAt.fun_sum (fun i _ => ((bump_smooth i).differentiable (by simp) _).hasDerivAt.const_mul (a i))
  have hh := (h.comp t ((hasDerivAt_id t).const_mul (duration n))).const_mul (duration n)
  change HasDerivAt (unitPacketScalar a) _ t at hh
  rw [hh.deriv,unitPacketScalarD]
  ring

end HarmonicCounterexample.AngularStream

end

noncomputable section


namespace HarmonicCounterexample.Berger

/-- The horizontal Ricci margin is smallest at the Berger dwell endpoint,
not at an untested point of the ramp. -/
lemma static_horizontal_margin {m a q qstar : ℝ} (hm : 1 < m) (ha : a^2 < 1)
    (hq : q ∈ Set.Icc 1 qstar)
    (hstar : 0 < m+1-2*qstar-(m-1)*a^2*qstar^(-1/m)) :
    0 < m+1-2*q-(m-1)*a^2*q^(-1/m) := by
  let F : ℝ → ℝ := fun x => m+1-2*x-(m-1)*a^2*x^(-1/m)
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt F (-2+(m-1)*a^2/m*x^(-1/m-1)) x := by
    have hp := Real.hasDerivAt_rpow_const (p := -1/m) (Or.inl (by linarith : x ≠ 0))
    convert! ((hasDerivAt_const x (m+1)).sub ((hasDerivAt_id x).const_mul 2)).sub
      (hp.const_mul ((m-1)*a^2)) using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hn (x : ℝ) (hx : 1 ≤ x) : -2+(m-1)*a^2/m*x^(-1/m-1) ≤ 0 := by
    have hm0 : 0 < m := by linarith
    have hc0 : 0 ≤ (m-1)*a^2/m := div_nonneg (mul_nonneg (by linarith) (sq_nonneg a)) hm0.le
    have hc1 : (m-1)*a^2/m ≤ 1 := by
      apply (div_le_iff₀ hm0).2
      nlinarith [sq_nonneg a]
    have hp : x^(-1/m-1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by have := div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) hm0.le; linarith)
    have hb := (mul_le_mul_of_nonneg_left hp hc0).trans (by simpa using hc1)
    linarith
  have hanti : AntitoneOn F (Set.Icc 1 qstar) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 qstar)
    · intro x hx
      exact (hd x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx).1).hasDerivWithinAt
    · intro x hx
      exact hn x (interior_subset hx).1
  exact hstar.trans_le (hanti hq ⟨hq.1.trans hq.2,le_rfl⟩ hq.2)

end HarmonicCounterexample.Berger

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter
open scoped Topology

def qstar : ℝ := 101/100

def a : ℝ := Real.sqrt ((99853/100000:ℝ)*qstar^(1/15:ℝ))

lemma qstar_pos : 0<qstar := by norm_num [qstar]
lemma qstar_ge_one : 1≤qstar := by norm_num [qstar]
lemma a_pos : 0<a := Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.rpow_pos_of_pos qstar_pos _))
lemma a_square : a^2=(99853/100000:ℝ)*qstar^(1/15:ℝ) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Real.rpow_nonneg qstar_pos.le _))

lemma qstar_small_power : qstar^(1/15:ℝ) ≤ 1001/1000 := by
  have hp : qstar ≤ (1001/1000:ℝ)^15 := by norm_num [qstar]
  have hh := Real.rpow_le_rpow qstar_pos.le hp (by norm_num : (0:ℝ) ≤ 1/15)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1001/1000)] at hh
  norm_num at hh ⊢
  exact hh

lemma a_square_lt_one : a^2<1 := by
  rw [a_square]
  have hh := mul_le_mul_of_nonneg_left qstar_small_power (by norm_num : (0:ℝ) ≤ 99853/100000)
  linarith

lemma a_lt_one : a<1 := by nlinarith [a_pos,a_square_lt_one]

lemma a_lower : 99/100 ≤ a := by
  have h := Real.one_le_rpow qstar_ge_one (by norm_num : (0:ℝ) ≤ 1/15)
  have he := a_square
  nlinarith [a_pos]

lemma scale_total_lower : (4/5:ℝ) ≤ Scale.total := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
    (by norm_num : (-1:ℝ) ≤ -1/4)
  norm_num at h
  unfold Scale.total
  linarith [Scale.primitive_nonneg 4]

lemma a_close : Real.exp (-Scale.total/4) ≤ a := by
  rw [← Real.exp_log a_pos,Real.exp_le_exp]
  have h := Real.one_sub_inv_le_log_of_pos a_pos
  have hi : a⁻¹ ≤ (100/99:ℝ) := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<99/100) a_lower
    simpa using hh
  linarith [scale_total_lower]

lemma exists_scale : ∃ μ:ℝ,0<μ ∧ μ≤1/4 ∧
    Tendsto (Scale.profile μ) atTop (𝓝 a) ∧ Real.exp (-μ*Scale.total)=a :=
  Scale.choose_scale a_pos a_lt_one a_close

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma orthogonalMatrix_eigen (T:E→L[ℝ]E) (h:T.toLinearMap.IsSymmetric) :
    orthogonalMatrix (h.eigenvectorBasis rfl) T=Matrix.diagonal (h.eigenvalues rfl) := by
  change LinearMap.toMatrix _ _ T.toLinearMap=_
  exact h.toMatrix_eigenvectorBasis rfl
structure SpectralData (T:E→L[ℝ]E) where
  basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E
  value : Fin (Module.finrank ℝ E)→ℝ
  eigen : ∀ i,T (basis i)=value i • basis i
  diagonal : orthogonalMatrix basis T=Matrix.diagonal value

def spectralData (T:E→L[ℝ]E) (h:T.toLinearMap.IsSymmetric) : SpectralData T where
  basis := h.eigenvectorBasis rfl
  value := h.eigenvalues rfl
  eigen i := h.apply_eigenvectorBasis rfl i
  diagonal := orthogonalMatrix_eigen T h
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Berger Angular LinearODE Control ComplexAngular
open scoped InnerProductSpace

abbrev Index (l:ℕ) := Fin (Module.finrank ℝ (H l))
abbrev CS := ComplexStructure (Fin 8⊕Fin 8)
def Jround : ComplexStructure (Fin 16) := (ComplexStructure.block 8).reindex (finSumFinEquiv (m:=8) (n:=8)).symm

def D (l:ℕ) (J:CS) : H l→L[ℝ]H l :=
  rotationCLM (J.reindex (finSumFinEquiv (m:=8) (n:=8)).symm) (l+2)*rotationCLM (J.reindex (finSumFinEquiv (m:=8) (n:=8)).symm) (l+2)

def Dround (l:ℕ) : H l→L[ℝ]H l := D l (ComplexStructure.block 8)

instance CSnonempty : Nonempty CS := ⟨ComplexStructure.block 8⟩

lemma D_symmetric (l:ℕ) (J:CS) : (D l J).IsSymmetric :=
  rotationCLM_square_symmetric _ _

lemma Dround_symmetric (l:ℕ) : (Dround l).toLinearMap.IsSymmetric := D_symmetric l _

def spectrum (l:ℕ) : SpectralData (Dround l) := spectralData (Dround l) (Dround_symmetric l)
abbrev basis (l:ℕ) : OrthonormalBasis (Index l) ℝ (H l) := (spectrum l).basis
abbrev d0 (l:ℕ) : Index l→ℝ := (spectrum l).value

lemma Dround_diagonal (l:ℕ) : orthogonalMatrix (basis l) (Dround l)=Matrix.diagonal (d0 l) := by
  with_reducible exact (spectrum l).diagonal

def degree (l:ℕ) : ℝ := (l:ℝ)+2
def B (l:ℕ) : ℝ := degree l*(degree l+14)
def beta : ℝ := (a^2)⁻¹
def theta (l:ℕ) : ℝ := -7+Real.sqrt (49+beta*B l)

lemma degree_pos (l:ℕ) : 0<degree l := by unfold degree;positivity
lemma B_pos (l:ℕ) : 0<B l := mul_pos (degree_pos l) (by linarith [degree_pos l])
lemma beta_pos : 0<beta := inv_pos.mpr (sq_pos_of_pos a_pos)
lemma theta_pos (l:ℕ) : 0<theta l := by
  have hb := mul_pos beta_pos (B_pos l)
  have h := Real.sq_sqrt (show 0≤49+beta*B l by linarith)
  have hn := Real.sqrt_nonneg (49+beta*B l)
  unfold theta;nlinarith
lemma theta_root (l:ℕ) : beta*B l-14*theta l-(theta l)^2=0 := by
  have h := Real.sq_sqrt (show 0≤49+beta*B l by have := mul_pos beta_pos (B_pos l);linarith)
  unfold theta;nlinarith

lemma D_nonpos (l:ℕ) (J:CS) (v:H l) : inner ℝ v (D l J v) ≤ 0 := by
  have h := rotationCLM_square_nonpos (J.reindex (finSumFinEquiv (m:=8) (n:=8)).symm) (l+2) v
  exact h

lemma D_lower (l:ℕ) (J:CS) (v:H l) : -(B l*‖v‖^2)≤ inner ℝ v (D l J v) := by
  have h := rotationCLM_square_lower (J.reindex (finSumFinEquiv (m:=8) (n:=8)).symm) (l+2) v
  change _ ≤ inner ℝ v (D l J v) at h
  simp only [Nat.cast_add,Nat.cast_ofNat] at h
  have hb : (l+2:ℝ)^2≤B l := by unfold B degree;nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  exact (by nlinarith [sq_nonneg ‖v‖] : -(B l*‖v‖^2)≤-(l+2:ℝ)^2*‖v‖^2).trans h

def system (L:ℕ) : PulseSystem (fun l:Fin L=>H l.val) (fun l:Fin L=>Index l.val) CS where
  basis l := basis l.val
  r := 1/15
  p₀ := 14
  γ := 10
  M := 2
  B l := B l.val
  β _ := beta
  θ l := theta l.val
  D l J := D l.val J
  hD l := D_nonpos l.val
  hBD l := D_lower l.val
  hM := by norm_num
  hB l := (B_pos l.val).le
  hθ l := theta_pos l.val
  hγ := by norm_num
  hden l := by have := theta_pos l.val;linarith
  hroot l := theta_root l.val

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Control Berger
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators

lemma D_trace (l:ℕ) (J:CS) : LinearMap.trace ℝ (H l) (D l J).toLinearMap=
    -(B l/15)*(Module.finrank ℝ (H l):ℝ) := by
  have h := rotation_square_trace16 (J.reindex (finSumFinEquiv (m:=8) (n:=8)).symm) (l+2)
  simp only [Nat.cast_add,Nat.cast_ofNat] at h
  exact h

lemma D_toLinearMap (l:ℕ) (J:CS) : (D l J).toLinearMap=
    rotation (J.reindex finSumFinEquiv.symm) (l+2)*rotation (J.reindex finSumFinEquiv.symm) (l+2) := by
  ext P
  rfl

end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Cycling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter
open scoped BigOperators Topology

namespace HarmonicCounterexample.Cycling

def partialSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, f j

end HarmonicCounterexample.Cycling

end

noncomputable section
open Filter
open scoped BigOperators Topology
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Cycling
open Fin.NatCast Matrix
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- Actual chronological product of endpoint transmission operators. -/
def transferOrbit (T : ℕ → E →L[ℝ] E) (x : E) : ℕ → E
  | 0 => x
  | n+1 => T n (transferOrbit T x n)

/-- The signed amplitudes retain all determinant-correcting signs. -/
def orbitAmplitude (π : Equiv.Perm ι) (σ : ι → ℝ) (s : ℕ → ℝ)
    (d : ℕ → ι → ℝ) (i : ι) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n,s j*σ ((π^[j]) i)*d j ((π^[j]) i)

/-- A determinant-one signed permutation with the requested underlying cycle.
One sign correction at i0 is enough and does not alter any coordinate norm. -/
def signedPermutation (π : Equiv.Perm ι) (i₀ : ι) : Matrix ι ι ℝ :=
  (π⁻¹).permMatrix ℝ * Matrix.diagonal (fun i => if i=i₀ then (π.sign:ℝ) else 1)

lemma signedPermutation_det (π : Equiv.Perm ι) (i₀ : ι) :
    (signedPermutation π i₀).det=1 := by
  rw [signedPermutation,Matrix.det_mul,Matrix.det_permutation,Matrix.det_diagonal]
  simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true, if_true,Equiv.Perm.sign_inv]
  have h := Int.units_eq_one_or (π.sign)
  rcases h with h|h <;> simp [h]

end HarmonicCounterexample.Cycling

end

noncomputable section


namespace HarmonicCounterexample.Cycling
open Module LinearODE
open scoped BigOperators InnerProductSpace
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

def fromMatrix (b:OrthonormalBasis ι ℝ E) (M:Matrix ι ι ℝ) : E→L[ℝ]E :=
  ((LinearMap.toMatrix b.toBasis b.toBasis).symm M).toContinuousLinearMap

def weightedCycle (b:OrthonormalBasis ι ℝ E) (π:Equiv.Perm ι) (i₀:ι)
    (s:ℝ) (d:ι→ℝ) : E→L[ℝ]E :=
  fromMatrix b (s • (Matrix.diagonal d*signedPermutation π i₀))

omit [FiniteDimensional ℝ E] in
lemma transferOrbit_linear (T:ℕ→E→L[ℝ]E) (n:ℕ) : ∃U:E→L[ℝ]E,∀x,transferOrbit T x n=U x := by
  induction n with
  | zero => exact ⟨1,fun _=>rfl⟩
  | succ n ih =>
    obtain ⟨U,hU⟩:=ih
    exact ⟨T n*U,fun x=>by rw [transferOrbit,hU];rfl⟩

end HarmonicCounterexample.Cycling

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped Topology

lemma pulse_unique {i j : ℕ} {t : ℝ}
    (hi : t ∈ Icc (time i) (time i+pulse i))
    (hj : t ∈ Icc (time j) (time j+pulse j)) : i=j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have ht := time_strictMono.monotone (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one,time_succ] at ht
    linarith [hi.2,hj.1,pulse_pos i,dwell_pos i]
  · have ht := time_strictMono.monotone (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one,time_succ] at ht
    linarith [hj.2,hi.1,pulse_pos j,dwell_pos j]

def pulseIndex (j0 : ℕ) (t : ℝ) : Option ℕ := by
  classical
  exact if h : ∃ j,j0 ≤ j ∧ t ∈ Icc (time j) (time j+pulse j) then some h.choose else none

lemma pulseIndex_some {j0 j : ℕ} {t : ℝ} (hj : j0 ≤ j)
    (ht : t ∈ Icc (time j) (time j+pulse j)) : pulseIndex j0 t=some j := by
  classical
  unfold pulseIndex
  split_ifs with h
  · rw [pulse_unique h.choose_spec.2 ht]
  · exact (h ⟨j,hj,ht⟩).elim

lemma pulseIndex_spec {j0 j : ℕ} {t : ℝ} (h : pulseIndex j0 t=some j) :
    j0 ≤ j ∧ t ∈ Icc (time j) (time j+pulse j) := by
  classical
  unfold pulseIndex at h
  split_ifs at h with he
  · cases Option.some.inj h;exact he.choose_spec

lemma pulseIndex_none_iff {j0 : ℕ} {t : ℝ} : pulseIndex j0 t=none ↔
    ∀ j,j0 ≤ j → t ∉ Icc (time j) (time j+pulse j) := by
  constructor
  · intro h j hj ht
    rw [pulseIndex_some hj ht] at h;contradiction
  · intro h
    classical
    unfold pulseIndex
    split_ifs with he
    · exact (h he.choose he.choose_spec.1 he.choose_spec.2).elim
    · rfl

/-- The union of the physical closed pulse intervals is locally finite. -/
lemma pulseIndex_local_none {j0 : ℕ} {t : ℝ} (h : pulseIndex j0 t=none) :
    ∀ᶠ u in 𝓝 t,pulseIndex j0 u=none := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (time_atTop.eventually_gt_atTop (t+1))
  have hf (i : Fin N) : ∀ᶠ u in 𝓝 t,j0 ≤ (i:ℕ) → u ∉ Icc (time i) (time i+pulse i) := by
    by_cases hi : j0 ≤ (i:ℕ)
    · have hh : ∀ᶠ u in 𝓝 t,u ∉ Icc (time i) (time i+pulse i) :=
        isClosed_Icc.isOpen_compl.mem_nhds (pulseIndex_none_iff.1 h i hi)
      exact hh.mono (fun _ hu _ => hu)
    · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)
  have hf' : ∀ᶠ u in 𝓝 t,∀ i : Fin N,j0 ≤ (i:ℕ) → u ∉ Icc (time i) (time i+pulse i) :=
    Filter.eventually_all.2 hf
  filter_upwards [hf',eventually_lt_nhds (show t<t+1 by linarith)] with u hu hu'
  apply pulseIndex_none_iff.2
  intro j hj hjt
  by_cases hjN : j<N
  · exact hu ⟨j,hjN⟩ hj hjt
  · linarith [(hN j (le_of_not_gt hjN)),hjt.1]

lemma pulseIndex_local_some {j0 j : ℕ} {t : ℝ} (hj : j0 ≤ j)
    (ht : t ∈ Ioo (time j) (time j+pulse j)) :
    ∀ᶠ u in 𝓝 t,pulseIndex j0 u=some j := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact pulseIndex_some hj ⟨hu.1.le,hu.2.le⟩

variable {n : ℕ}
/-- One angular choice for the ENTIRE infinite history. At all diagonal legs
it is the distinguished background choice `none`. -/
def globalSlot (d : ℝ → Fin n) (j0 : ℕ) (t : ℝ) : Option (Fin n) :=
  match pulseIndex j0 t with
  | none => none
  | some j => some (d ((t-time j)/pulse j))

lemma globalSlot_local_or_round (d : ℝ → Fin n)
    (hd : ∀ t,(∀ᶠ u in 𝓝 t,d u=d t) ∨
      (∀ᶠ u in 𝓝 t,∀ a : Fin n → ℝ,unitPacketScalar a u=0))
    (s : ℕ → Fin n → ℝ) (qstar : ℝ) (j0 : ℕ) (t : ℝ) :
    (∀ᶠ u in 𝓝 t,globalSlot d j0 u=globalSlot d j0 t) ∨
      (∀ᶠ u in 𝓝 t,scalar s qstar j0 u=1) := by
  cases h : pulseIndex j0 t with
  | none =>
    left;filter_upwards [pulseIndex_local_none h] with u hu
    simp only [globalSlot,hu,h]
  | some j =>
    obtain ⟨hj,hlo,hhi⟩ := pulseIndex_spec h
    by_cases hlo' : time j=t
    · subst t;exact Or.inr (scalar_start_collar s qstar hj)
    by_cases hhi' : t=time j+pulse j
    · subst t;exact Or.inr (scalar_end_collar s qstar hj)
    have ht : t ∈ Ioo (time j) (time j+pulse j) := ⟨lt_of_le_of_ne hlo hlo',lt_of_le_of_ne hhi hhi'⟩
    have hlocal := pulseIndex_local_some hj ht
    have hc : Tendsto (fun u => (u-time j)/pulse j) (𝓝 t) (𝓝 ((t-time j)/pulse j)) :=
      ((continuous_id.sub continuous_const).div_const _).continuousAt
    rcases hd ((t-time j)/pulse j) with he|he
    · left;filter_upwards [hlocal,hc.eventually he] with u hu he
      simp only [globalSlot,hu,h,he]
    · right;filter_upwards [isOpen_Ioo.mem_nhds ht,hc.eventually he] with u hu he
      rw [scalar_pulse s hj hu.1.le hu.2.le,he (s j),mul_zero,add_zero]

end HarmonicCounterexample.AngularStream

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_HopfSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Certificate
open scoped BigOperators

/-- Convexity of d(d+h), proved by the exact nonnegative-square identity.
This is used to certify a strict mean-exponent bound from rational eigenvalues. -/
theorem mean_root_lt {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (h k : ℝ) (hw : ∀ i ∈ s,0 ≤ w i) (hkh : 0 < 2*k+h)
    (hspec : (∑ i ∈ s,w i*(d i*(d i+h))) < k*(k+h)*∑ i ∈ s,w i) :
    (∑ i ∈ s,w i*d i) < k*∑ i ∈ s,w i := by
  have hsq : 0 ≤ ∑ i ∈ s,w i*(d i-k)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have he : (∑ i ∈ s,w i*(d i-k)^2) =
      (∑ i ∈ s,w i*(d i*(d i+h)))-(2*k+h)*(∑ i ∈ s,w i*d i)+
        k^2*∑ i ∈ s,w i := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hsq
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_left hn hkh.le
  nlinarith

/-- A paired charge count, as a rational integer-valued polynomial. -/
def pairMultiplicity (l b : ℕ) : ℚ :=
  2*((l:ℚ)+7)/7*(binomRat (b+6) 6*binomRat ((l:ℚ)-b+6) 6)

lemma pairMultiplicity_sum (l b : ℕ) :
    (∑ i ∈ Finset.range (b+1),pairMultiplicity l i) =
      2*((l:ℚ)+7)/7*countPrefix l b := by
  rw [countPrefix_sum,Finset.mul_sum]
  rfl

lemma pairMultiplicity_charge_sum (l b : ℕ) :
    (∑ i ∈ Finset.range (b+1),pairMultiplicity l i*((l:ℚ)-2*i)^2) =
      2*((l:ℚ)+7)/7*chargePrefix l b := by
  rw [chargePrefix_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold pairMultiplicity
  ring

end HarmonicCounterexample.Certificate

end

noncomputable section


namespace HarmonicCounterexample.Certificate
open scoped BigOperators

/-- The exact source Hopf multiplicity, obtained as the bihomogeneous kernel
minus its Laplacian target, not an asymptotic density. -/
def hopfMultiplicity (a b : ℕ) : ℕ :=
  (a+7).choose 7*(b+7).choose 7-(a+6).choose 7*(b+6).choose 7

lemma binomRat_seven_from_six (x : ℚ) :
    binomRat (x+6) 7 = x/7*binomRat (x+6) 6 := by
  have h := binomRat_mul_succ (x+6) 6
  norm_num only at h
  linear_combination (1/7:ℚ)*h

lemma hopfMultiplicity_rat (a b : ℕ) :
    (hopfMultiplicity a b:ℚ) = ((a:ℚ)+b+7)/7*
      (binomRat (a+6) 6*binomRat (b+6) 6) := by
  have ha : (a+6).choose 7 ≤ (a+7).choose 7 := Nat.choose_le_choose 7 (by omega)
  have hb : (b+6).choose 7 ≤ (b+7).choose 7 := Nat.choose_le_choose 7 (by omega)
  rw [hopfMultiplicity,Nat.cast_sub (Nat.mul_le_mul ha hb),Nat.cast_mul,Nat.cast_mul,
    ← binomRat_nat,← binomRat_nat,← binomRat_nat,← binomRat_nat]
  push_cast
  rw [show (a:ℚ)+7=((a:ℚ)+6)+1 by ring,
    show (b:ℚ)+7=((b:ℚ)+6)+1 by ring,binomRat_step,binomRat_step,
    binomRat_seven_from_six,binomRat_seven_from_six]
  ring

lemma pairMultiplicity_eq {l b : ℕ} (hb : b ≤ l) :
    pairMultiplicity l b = 2*(hopfMultiplicity b (l-b):ℚ) := by
  rw [hopfMultiplicity_rat]
  unfold pairMultiplicity
  rw [Nat.cast_sub hb]
  ring

end HarmonicCounterexample.Certificate

end

noncomputable section


namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def biWeight : ι ⊕ ι → ℕ × ℕ := Sum.elim (fun _ => (1,0)) (fun _ => (0,1))

def biSpace (p q : ℕ) : Submodule ℂ (SplitPolynomial ι) :=
  weightedHomogeneousSubmodule ℂ biWeight (p,q)

omit [DecidableEq ι] in
lemma biWeight_apply (d : (ι ⊕ ι) →₀ ℕ) :
    weight biWeight d = (∑ i : ι,d (Sum.inl i),∑ i : ι,d (Sum.inr i)) := by
  rw [weight_eq_sum,Fintype.sum_sum_type]
  have hf (f : ι → ℕ×ℕ) : (∑ i,f i).1 = ∑ i,(f i).1 :=
    map_sum (AddMonoidHom.fst ℕ ℕ) f Finset.univ
  have hg (f : ι → ℕ×ℕ) : (∑ i,f i).2 = ∑ i,(f i).2 :=
    map_sum (AddMonoidHom.snd ℕ ℕ) f Finset.univ
  apply Prod.ext <;> simp [biWeight,Prod.smul_mk,hf,hg]

abbrev DegreeIndex (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) :=
  ↥((Finset.univ : Finset ι).finsuppAntidiag p)

lemma degreeIndex_mem (d : ι →₀ ℕ) (p : ℕ) :
    d ∈ (Finset.univ : Finset ι).finsuppAntidiag p ↔ ∑ i : ι,d i = p := by
  simp [Finset.mem_finsuppAntidiag]

/-- The actual monomials of bidegree (p,q) are independently chosen left and
right multisets. This is an equivalence, not an assumed multiplicity. -/
def biIndexEquiv (p q : ℕ) :
    {d : (ι ⊕ ι) →₀ ℕ | weight biWeight d = (p,q)} ≃
      DegreeIndex ι p × DegreeIndex ι q where
  toFun d :=
    (⟨(sumFinsuppEquivProdFinsupp d.1).1, (degreeIndex_mem _ _).2 (by
      simpa only [biWeight_apply,Prod.fst, fst_sumFinsuppEquivProdFinsupp] using congrArg Prod.fst d.property)⟩,
     ⟨(sumFinsuppEquivProdFinsupp d.1).2, (degreeIndex_mem _ _).2 (by
      simpa only [biWeight_apply,Prod.snd, snd_sumFinsuppEquivProdFinsupp] using congrArg Prod.snd d.property)⟩)
  invFun e := ⟨sumFinsuppEquivProdFinsupp.symm (e.1.1,e.2.1),by
    change weight biWeight _ = (p,q)
    rw [biWeight_apply]
    apply Prod.ext
    · simpa only [sumFinsuppEquivProdFinsupp_symm_inl] using (degreeIndex_mem _ _).1 e.1.2
    · simpa only [sumFinsuppEquivProdFinsupp_symm_inr] using (degreeIndex_mem _ _).1 e.2.2⟩
  left_inv d := Subtype.ext (sumFinsuppEquivProdFinsupp.symm_apply_apply d.1)
  right_inv e := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (sumFinsuppEquivProdFinsupp.apply_symm_apply (e.1.1,e.2.1))
    · exact congrArg Prod.snd (sumFinsuppEquivProdFinsupp.apply_symm_apply (e.1.1,e.2.1))

instance biIndex_fintype (p q : ℕ) :
    Fintype {d : (ι ⊕ ι) →₀ ℕ | weight biWeight d = (p,q)} :=
  Fintype.ofEquiv _ (biIndexEquiv p q).symm

lemma biSpace_finrank (p q : ℕ) :
    Module.finrank ℂ (biSpace (ι := ι) p q) =
      (Fintype.card ι+p-1).choose p * (Fintype.card ι+q-1).choose q := by
  classical
  rw [biSpace,weightedHomogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ)
      {d : (ι ⊕ ι) →₀ ℕ | weight biWeight d = (p,q)}).finrank_eq]
  rw [Module.finrank_finsupp_self (R := ℂ) (ι := {d : (ι ⊕ ι) →₀ ℕ | weight biWeight d = (p,q)}),
    Fintype.card_congr (biIndexEquiv p q),Fintype.card_prod]
  simp only [DegreeIndex,Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ]

instance biSpace_finite (p q : ℕ) : FiniteDimensional ℂ (biSpace (ι := ι) p q) := by
  rw [biSpace,weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ)
    {d : (ι ⊕ ι) →₀ ℕ | weight biWeight d = (p,q)}).symm

end HarmonicCounterexample.ComplexAngular

end

noncomputable section


namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma conjugate_mem_biSpace {P : SplitPolynomial ι} {p q : ℕ}
    (hP : P ∈ biSpace p q) : conjugate P ∈ biSpace p q := by
  intro d hd
  apply hP
  intro hz
  exact hd (by rw [coeff_conjugate,hz,star_zero])

omit [DecidableEq ι] in
lemma quadric_bihomogeneous : (quadric ι).IsWeightedHomogeneous biWeight (1,1) := by
  apply IsWeightedHomogeneous.sum
  intro i _
  exact (isWeightedHomogeneous_X ℂ biWeight (Sum.inl i)).mul
    (isWeightedHomogeneous_X ℂ biWeight (Sum.inr i))

def biQuadricMultiply (p q : ℕ) : biSpace (ι := ι) p q →ₗ[ℂ] biSpace (ι := ι) (p+1) (q+1) where
  toFun P := ⟨quadric ι*P, by
    change (quadric ι*(P : SplitPolynomial ι)).IsWeightedHomogeneous biWeight (p+1,q+1)
    have h := quadric_bihomogeneous.mul P.property
    simpa only [Prod.mk_add_mk,Nat.add_comm 1] using h⟩
  map_add' P Q := Subtype.ext (mul_add _ _ _)
  map_smul' c P := Subtype.ext (mul_smul_comm _ _ _)

omit [DecidableEq ι] in
lemma biQuadricMultiply_injective [Nontrivial ι] (p q : ℕ) :
    Function.Injective (biQuadricMultiply (ι := ι) p q) := by
  intro P Q h
  apply Subtype.ext
  exact mul_left_cancel₀ (quadric_irreducible.ne_zero) (congrArg Subtype.val h)

def biLaplacian (p q : ℕ) : biSpace (ι := ι) (p+1) (q+1) →ₗ[ℂ] biSpace (ι := ι) p q where
  toFun P := ⟨mixedLaplacian P,by
    rw [mixedLaplacian_apply]
    apply IsWeightedHomogeneous.sum
    intro i _
    have h : (pderiv (Sum.inr i) (P : SplitPolynomial ι)).IsWeightedHomogeneous biWeight (p+1,q) :=
      P.property.pderiv (by simp [biWeight])
    exact h.pderiv (by simp [biWeight])⟩
  map_add' P Q := Subtype.ext (map_add mixedLaplacian (P : SplitPolynomial ι) (Q : SplitPolynomial ι))
  map_smul' c P := Subtype.ext (map_smul mixedLaplacian c (P : SplitPolynomial ι))

lemma biLaplacian_surjective [Nontrivial ι] (p q : ℕ) :
    Function.Surjective (biLaplacian (ι := ι) p q) := by
  intro Q
  obtain ⟨φ,hφ⟩ := LinearMap.dualMap_surjective_of_injective (biQuadricMultiply_injective p q)
    (subspaceFischer (biSpace p q) Q)
  obtain ⟨P,hP⟩ := subspaceFischer_surjective (biSpace (p+1) (q+1))
    (fun _ h => conjugate_mem_biSpace h) φ
  refine ⟨P,subspaceFischer_injective (biSpace p q) (fun _ h => conjugate_mem_biSpace h) ?_⟩
  ext R
  have h := congrArg (fun f : Module.Dual ℂ (biSpace (ι := ι) p q) => f R) hφ
  rw [← hP] at h
  change fischer (P : SplitPolynomial ι) (quadric ι*R) = fischer (Q : SplitPolynomial ι) R at h
  change fischer (mixedLaplacian (P : SplitPolynomial ι)) R = _
  rw [fischer_symm,← fischer_quadric,fischer_symm]
  exact h

/-- Actual bihomogeneous harmonic polynomials. -/
def biHarmonic (p q : ℕ) : Submodule ℂ (SplitPolynomial ι) :=
  biSpace p q ⊓ LinearMap.ker mixedLaplacian

instance biHarmonic_finite (p q : ℕ) : FiniteDimensional ℂ (biHarmonic (ι := ι) p q) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)

def biKernelEquiv (p q : ℕ) : LinearMap.ker (biLaplacian (ι := ι) p q) ≃ₗ[ℂ]
    biHarmonic (ι := ι) (p+1) (q+1) where
  toFun P := ⟨P.val.val,⟨P.val.property,congrArg Subtype.val P.property⟩⟩
  invFun P := ⟨⟨P.val,P.property.1⟩,Subtype.ext P.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma biHarmonic_finrank_add [Nontrivial ι] (p q : ℕ) :
    Module.finrank ℂ (biHarmonic (ι := ι) (p+1) (q+1)) +
      (Fintype.card ι+p-1).choose p * (Fintype.card ι+q-1).choose q =
      (Fintype.card ι+p).choose (p+1) * (Fintype.card ι+q).choose (q+1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (biLaplacian (ι := ι) p q)
  rw [LinearMap.range_eq_top.2 (biLaplacian_surjective p q),finrank_top,
    (biKernelEquiv p q).finrank_eq,biSpace_finrank,biSpace_finrank] at h
  simpa only [show Fintype.card ι+(p+1)-1 = Fintype.card ι+p by omega,
    show Fintype.card ι+(q+1)-1 = Fintype.card ι+q by omega,Nat.add_comm] using h

end HarmonicCounterexample.ComplexAngular

end

noncomputable section


namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma biSpace_left_weight {p q : ℕ} {P : SplitPolynomial ι}
    (hP : P ∈ biSpace p q) :
    P.IsWeightedHomogeneous (Sum.elim (fun _ : ι => 1) (fun _ : ι => 0)) p := by
  intro d hd
  have he := congrArg Prod.fst (hP hd)
  rw [biWeight_apply] at he
  simpa [weight_eq_sum,Fintype.sum_sum_type] using he

omit [DecidableEq ι] in
lemma biSpace_right_weight {p q : ℕ} {P : SplitPolynomial ι}
    (hP : P ∈ biSpace p q) :
    P.IsWeightedHomogeneous (Sum.elim (fun _ : ι => 0) (fun _ : ι => 1)) q := by
  intro d hd
  have he := congrArg Prod.snd (hP hd)
  rw [biWeight_apply] at he
  simpa [weight_eq_sum,Fintype.sum_sum_type] using he

omit [DecidableEq ι] in
lemma biSpace_leftEuler {p q : ℕ} {P : SplitPolynomial ι}
    (hP : P ∈ biSpace p q) :
    ∑ i : ι,X (Sum.inl i)*pderiv (Sum.inl i) P=(p:ℂ) • P := by
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,one_smul,zero_smul,
    Finset.sum_const_zero,add_zero,Nat.cast_smul_eq_nsmul] using
      (biSpace_left_weight hP).sum_weight_X_mul_pderiv

omit [DecidableEq ι] in
lemma biSpace_rightEuler {p q : ℕ} {P : SplitPolynomial ι}
    (hP : P ∈ biSpace p q) :
    ∑ i : ι,X (Sum.inr i)*pderiv (Sum.inr i) P=(q:ℂ) • P := by
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,one_smul,zero_smul,
    Finset.sum_const_zero,zero_add,Nat.cast_smul_eq_nsmul] using
      (biSpace_right_weight hP).sum_weight_X_mul_pderiv

end HarmonicCounterexample.ComplexAngular

end

noncomputable section


namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open HarmonicCounterexample.ComplexAngular
open scoped BigOperators

lemma splitMatrix_block (s : ℕ) : splitMatrix (ComplexStructure.block s)=
    Matrix.diagonal (Sum.elim (fun _ : Fin s => Complex.I) (fun _ : Fin s => -Complex.I)) := by
  ext a b
  rcases a with a|a <;> rcases b with b|b <;> by_cases hab : a=b <;>
    simp [splitMatrix,ComplexStructure.block,coordinateSign,coordinatePlane,
      Matrix.fromBlocks,Matrix.diagonal,hab] <;> ring

/-- The true Hopf vector field on actual bihomogeneous polynomials has its
literal integer charge p-q; it is not postulated as a spectral label. -/
lemma hopf_charge {s p q : ℕ} {P : SplitPolynomial (Fin s)}
    (hP : P ∈ biSpace p q) :
    linearField (splitMatrix (ComplexStructure.block s)) P=
      (Complex.I*((p:ℂ)-(q:ℂ))) • P := by
  rw [splitMatrix_block,linearField_apply]
  simp only [Matrix.diagonal_apply,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,← Finset.smul_sum,neg_smul,Finset.sum_neg_distrib,
    biSpace_leftEuler hP,biSpace_rightEuler hP,smul_smul]
  rw [← sub_eq_add_neg,← sub_smul,mul_sub]

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.RealForm
open ComplexStarModule
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

lemma realPart_map (T : Module.End ℂ V) (hT : ∀ x,T (star x)=star (T x)) (x : V) :
    realPart (T x)=restrictReal T (realPart x) := by
  have h := congrArg (fun A : Module.End ℂ V => realPart (A x)) (complexify_restrictReal T hT)
  rw [complexify_realPart] at h
  exact h.symm

end HarmonicCounterexample.RealForm

end

noncomputable section


namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

lemma biSpace_homogeneous {p q : ℕ} {P : SplitPolynomial ι} (hP : P∈biSpace p q) :
    P.IsHomogeneous (p+q) := by
  intro d hd
  have h := hP hd
  rw [biWeight_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [weight_eq_sum,Fintype.sum_sum_type]
  simpa using congrArg₂ (·+·) h1 h2

def biHarmonicInclusion (p q : ℕ) : biHarmonic (ι:=ι) p q →ₗ[ℂ] harmonicSpace ι (p+q) where
  toFun P := ⟨P.val,⟨biSpace_homogeneous P.property.1,P.property.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma biHarmonicInclusion_injective (p q : ℕ) :
    Function.Injective (biHarmonicInclusion (ι:=ι) p q) := by
  intro P Q h
  apply Subtype.ext
  exact congrArg (fun X : harmonicSpace ι (p+q) => X.val) h
end HarmonicCounterexample.ComplexAngular

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular Berger Berger.ComplexStructure ComplexStarModule

def biRealCartesian (p q : ℕ) : biHarmonic (ι:=Fin 8) p q →ₗ[ℝ]
    Angular.harmonicPolynomials 16 (p+q) :=
  (realCartesianHarmonic (p+q)).toLinearMap.comp
    (realPart.comp ((biHarmonicInclusion p q).restrictScalars ℝ))

lemma biHarmonic_charge (p q : ℕ) (P : biHarmonic (ι:=Fin 8) p q) :
    harmonicField (p+q) (ComplexStructure.block 8) (biHarmonicInclusion p q P)=
      (Complex.I*Complex.ofReal ((p:ℝ)-(q:ℝ))) • biHarmonicInclusion p q P := by
  apply Subtype.ext
  change linearField (splitFieldMatrix (ComplexStructure.block 8).matrix) P.val=_
  rw [splitFieldMatrix_complex]
  change linearField (splitMatrix (ComplexStructure.block 8)) P.val=
    (Complex.I*Complex.ofReal ((p:ℝ)-(q:ℝ))) • P.val
  simpa only [Complex.ofReal_sub,Complex.ofReal_natCast] using hopf_charge P.property.1

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma pderiv_left_zero {P : SplitPolynomial ι} {q : ℕ} (hP : P ∈ biSpace 0 q) (i : ι) :
    pderiv (Sum.inl i) P = 0 := by
  ext d
  rw [coeff_pderiv,MvPolynomial.coeff_zero]
  by_cases hc : P.coeff (d+single (Sum.inl i) 1) = 0
  · rw [hc,zero_mul]
  · have hw := biSpace_left_weight hP hc
    simp only [map_add,weight_single,Sum.elim_inl,one_smul] at hw
    omega

omit [DecidableEq ι] in
lemma pderiv_right_zero {P : SplitPolynomial ι} {p : ℕ} (hP : P ∈ biSpace p 0) (i : ι) :
    pderiv (Sum.inr i) P = 0 := by
  ext d
  rw [coeff_pderiv,MvPolynomial.coeff_zero]
  by_cases hc : P.coeff (d+single (Sum.inr i) 1) = 0
  · rw [hc,zero_mul]
  · have hw := biSpace_right_weight hP hc
    simp only [map_add,weight_single,Sum.elim_inr,one_smul] at hw
    omega

omit [DecidableEq ι] in
lemma biHarmonic_zero_right (p : ℕ) : biHarmonic (ι := ι) p 0 = biSpace p 0 := by
  apply inf_eq_left.2
  intro P hP
  change mixedLaplacian P = 0
  simp only [mixedLaplacian_apply,pderiv_right_zero hP,map_zero,Finset.sum_const_zero]

lemma biHarmonic_zero_left (q : ℕ) : biHarmonic (ι := ι) 0 q = biSpace 0 q := by
  apply inf_eq_left.2
  intro P hP
  change mixedLaplacian P = 0
  rw [mixedLaplacian_apply]
  apply Finset.sum_eq_zero
  intro i _
  have commutation (R : SplitPolynomial ι) (a b : ι ⊕ ι) :
      pderiv a (pderiv b R) = pderiv b (pderiv a R) := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hp hq => simp only [map_add,hp,hq]
    | mul_X P k hp =>
      simp only [pderiv_mul,map_add,hp]
      by_cases hi : a = k <;> by_cases hj : b = k
      · subst a; subst b; rfl
      · subst a; simp [Ne.symm hj]
      · subst b; simp [Ne.symm hi]
      · simp [Ne.symm hi,Ne.symm hj]
  rw [commutation,pderiv_left_zero hP,map_zero]

/-- Exact dimension formula including the holomorphic and antiholomorphic
boundary spaces. The subtracted term is absent there, as in the manuscript. -/
lemma biHarmonic_finrank [Nontrivial ι] (p q : ℕ) :
    Module.finrank ℂ (biHarmonic (ι := ι) p q) =
      (Fintype.card ι+p-1).choose p * (Fintype.card ι+q-1).choose q -
      if p = 0 ∨ q = 0 then 0 else
        (Fintype.card ι+p-2).choose (p-1) * (Fintype.card ι+q-2).choose (q-1) := by
  cases p with
  | zero =>
    rw [biHarmonic_zero_left,biSpace_finrank]
    simp
  | succ p =>
    cases q with
    | zero =>
      rw [biHarmonic_zero_right,biSpace_finrank]
      simp
    | succ q =>
      have he := biHarmonic_finrank_add (ι := ι) p q
      simp only [Nat.succ_ne_zero,false_or,ite_false, if_false,Nat.succ_sub_one]
      have hp : Fintype.card ι+p.succ-1 = Fintype.card ι+p := by omega
      have hq : Fintype.card ι+q.succ-1 = Fintype.card ι+q := by omega
      have hp' : Fintype.card ι+p.succ-2 = Fintype.card ι+p-1 := by omega
      have hq' : Fintype.card ι+q.succ-2 = Fintype.card ι+q-1 := by omega
      rw [hp,hq,hp',hq']
      omega

end HarmonicCounterexample.ComplexAngular

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular Control ComplexAngular Certificate
open scoped BigOperators

lemma biharmonic_dimension (p q:ℕ) :
    Module.finrank ℂ (biHarmonic (ι:=Fin 8) p q)=hopfMultiplicity p q := by
  rw [biHarmonic_finrank,hopfMultiplicity]
  simp only [Fintype.card_fin]
  congr 1
  · rw [show 8+p-1=p+7 by omega,show 8+q-1=q+7 by omega]
    rw [show (p+7).choose p=(p+7).choose 7 by
          rw [← Nat.choose_symm (show p≤p+7 by omega)];congr 1;omega,
        show (q+7).choose q=(q+7).choose 7 by
          rw [← Nat.choose_symm (show q≤q+7 by omega)];congr 1;omega]
  · split_ifs with h
    · rcases h with rfl|rfl <;> simp
    · have hp : 0<p := Nat.pos_of_ne_zero (fun hp=>h (Or.inl hp))
      have hq : 0<q := Nat.pos_of_ne_zero (fun hq=>h (Or.inr hq))
      rw [show 8+p-2=p+6 by omega,show 8+q-2=q+6 by omega]
      rw [show (p+6).choose (p-1)=(p+6).choose 7 by
            rw [← Nat.choose_symm (show p-1≤p+6 by omega)];congr 1;omega,
          show (q+6).choose (q-1)=(q+6).choose 7 by
            rw [← Nat.choose_symm (show q-1≤q+6 by omega)];congr 1;omega]

lemma biharmonic_real_dimension (p q:ℕ) :
    Module.finrank ℝ (biHarmonic (ι:=Fin 8) p q)=2*hopfMultiplicity p q := by
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,biharmonic_dimension]

end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SpectralSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Certificate
open scoped BigOperators

lemma charge_distinct {l p q:ℕ} (hp:2*p<l+2) (hq:2*q<l+2)
    (h:(-((p:ℝ)-(l+2-p:ℕ))^2)=(-((q:ℝ)-(l+2-q:ℕ))^2)) : p=q := by
  have hpl : p≤l+2 := by omega
  have hql : q≤l+2 := by omega
  rw [Nat.cast_sub hpl,Nat.cast_sub hql] at h
  have hp' : 2*(p:ℝ)<(l+2:ℕ) := by exact_mod_cast hp
  have hq' : 2*(q:ℝ)<(l+2:ℕ) := by exact_mod_cast hq
  have he : (p:ℝ)=q := by nlinarith
  exact_mod_cast he

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Certificate
open scoped BigOperators

lemma selectedGroup_degree (i:Fin 249) : (selectedGroup i).degree=49964+i.val := by
  have h : i.val<(selectedGroups.map GroupCertificate.degree).length := by
    rw [List.length_map,selectedGroups_length];exact i.isLt
  have he := congrArg (fun l:List ℕ=>l[i.val]?) selectedGroups_degrees
  simp only [List.getElem?_eq_getElem h,List.getElem_map] at he
  have hr : i.val<(List.range' 49964 249).length := by simp
  rw [List.getElem?_eq_getElem hr,List.getElem_range'] at he
  simpa only [Nat.one_mul,Option.some.injEq,selectedGroup] using he

end HarmonicCounterexample.Certificate

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PolarGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule Pulses AngularStream Berger Cartesian
open scoped Topology ContDiff

def horizontalScale (μ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Scale.profile μ t)^2*(q t)^(-1/15:ℝ)

def horizontalSlope (μ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Scale.slope μ t-logSlope q t/15

lemma horizontalScale_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqp : ∀ t,0<q t) (μ : ℝ) : ContDiff ℝ ∞ (horizontalScale μ q) :=
  ((Scale.profile_smooth μ).pow 2).mul (hq.rpow_const_of_ne (fun t => (hqp t).ne'))

lemma horizontalScale_pos {q : ℝ → ℝ} (hqp : ∀ t,0<q t) (μ t : ℝ) :
    0<horizontalScale μ q t :=
  mul_pos (sq_pos_of_pos (Scale.profile_pos μ t)) (Real.rpow_pos_of_pos (hqp t) _)

variable {n : ℕ}

lemma horizontalScale_initial (s : ℕ → Fin n → ℝ) (j0 : ℕ) (μ : ℝ)
    {t : ℝ} (ht : t ≤ 0) : horizontalScale μ (scalar s qstar j0) t=1 := by
  rw [horizontalScale,Scale.profile_initial (by linarith),scalar_initial s (ht.trans (time_pos j0).le)]
  simp

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter LinearODE
open scoped Topology ContDiff

def mu : ℝ := exists_scale.choose
lemma mu_pos : 0 < mu := exists_scale.choose_spec.1
lemma mu_le : mu≤1/4 := exists_scale.choose_spec.2.1
lemma profile_limit : Tendsto (Scale.profile mu) atTop (𝓝 a) := exists_scale.choose_spec.2.2.1
lemma scale_match : Real.exp (-mu*Scale.total)=a := exists_scale.choose_spec.2.2.2
lemma profile_lower (t:ℝ) : a≤Scale.profile mu t := by
  rw [← scale_match];exact Scale.profile_lower mu_pos.le t

def alpha (t:ℝ) : ℝ := (Scale.profile mu t^2)⁻¹
def drift (t:ℝ) : ℝ := 14+15*Scale.slope mu t

lemma alpha_smooth : ContDiff ℝ ∞ alpha :=
  ((Scale.profile_smooth mu).pow 2).inv (fun t=>pow_ne_zero _ (Scale.profile_pos mu t).ne')
lemma alpha_pos (t:ℝ) : 0<alpha t := inv_pos.mpr (sq_pos_of_pos (Scale.profile_pos mu t))
lemma alpha_bound (t:ℝ) : |alpha t|≤2 := by
  rw [abs_of_pos (alpha_pos t)]
  have hp := profile_lower t
  have h := a_lower
  unfold alpha
  apply (inv_le_comm₀ (sq_pos_of_pos (Scale.profile_pos mu t)) (by norm_num)).mpr
  norm_num
  nlinarith
lemma drift_smooth : ContDiff ℝ ∞ drift :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul Scale.weight_smooth))
lemma drift_bounds (t:ℝ) : 10≤drift t ∧ |drift t|≤14 := by
  have h1 := Scale.slope_lower mu_pos.le mu_le t
  have h2 := Scale.slope_nonpos mu_pos.le t
  dsimp [drift]
  constructor
  · linarith
  · rw [abs_of_nonneg (by linarith)];linarith
lemma alpha_center (t:ℝ) (ht:t≤0) : alpha t=1 := by
  simp only [alpha,Scale.profile_initial (ht.trans (by norm_num : (0:ℝ)≤2)),one_pow,inv_one]
lemma drift_center (t:ℝ) (ht:t≤0) : drift t=14 := by
  simp only [drift,Scale.slope,Scale.weight_zero (ht.trans (by norm_num : (0:ℝ)≤5/2)),mul_zero,add_zero]
lemma alpha_limit : Tendsto alpha atTop (𝓝 beta) :=
  (profile_limit.pow 2).inv₀ (pow_ne_zero _ a_pos.ne')
lemma drift_limit : Tendsto drift atTop (𝓝 14) := by
  unfold drift
  convert (tendsto_const_nhds (x := (14:ℝ))).add ((Scale.slope_limit mu).const_mul 15) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num

def geometry (L:ℕ) : HistoryGeometry (system L) where
  D₀ l := Dround l.val
  D₀nonpos l := D_nonpos l.val _
  BD₀ l := D_lower l.val _
  D₀symm l := D_symmetric l.val _
  Dsymm l := D_symmetric l.val
  qstar := qstar
  qstar_ge := qstar_ge_one
  l l := degree l.val
  lpos l := degree_pos l.val
  B₀ := 14
  B_eq _ := rfl
  α := alpha
  drift := drift
  Mp := 14
  Mpnonneg := by norm_num
  αsmooth := alpha_smooth
  driftContinuous := drift_smooth.continuous
  αbound := alpha_bound
  αnonneg t := (alpha_pos t).le
  driftBound t := (drift_bounds t).2
  αcenter := alpha_center
  driftCenter := drift_center
  αlimit _ := alpha_limit
  driftLimit := drift_limit
  driftLower := Filter.Eventually.of_forall (fun t=>(drift_bounds t).1)

end HarmonicCounterexample.Construction

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

def tensorContract (M T : Mat n) : ℝ := ∑ i, ∑ j, M i j * T i j

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

/-- Cartesian gradient and Hessian, with the same coordinate order as the
frozen definition of the Laplace--Beltrami operator. -/
def gradient (f : Space n → ℝ) (x : Space n) : Space n := fun i => coordDeriv i f x
def hessian (f : Space n → ℝ) (x : Space n) : Mat n := fun i j => coordDeriv i (coordDeriv j f) x
def euler (f : Space n → ℝ) (x : Space n) : ℝ := x ⬝ᵥ gradient f x
def hopfDerivative (J : ComplexStructure (Fin n)) (f : Space n → ℝ) (x : Space n) : ℝ :=
  (J.matrix *ᵥ x) ⬝ᵥ gradient f x

def euclideanLaplacian (f : Space n → ℝ) (x : Space n) : ℝ := (hessian f x).trace

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Cartesian
open Matrix Berger
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Polynomial-normalized coefficient.  This is constant in the Euclidean core. -/
def regularCoefficient (l : ℝ) (Y : ℝ → ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  Real.exp (-l*t)*Y t i

def synthesized (l : ℝ) (P : ι → Space n → ℝ) (Y : ℝ → ι → ℝ) (x : Space n) : ℝ :=
  ∑ i, regularCoefficient l Y i (logRadius x)*P i x

end HarmonicCounterexample.Cartesian

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Intrinsic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample
open Cartesian MeasureTheory.Measure
open scoped Pointwise

def radialBall (n : ℕ) (R : ℝ) : Set (Space n) := {x | radius x < R}

end HarmonicCounterexample

end

noncomputable section
open Matrix Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The source normalization keeps the angular volume unchanged by q. -/
def horizontalFactor (m : ℕ) (a q : ℝ) : ℝ := a^2 * q^((-1:ℝ)/(m:ℝ))

end HarmonicCounterexample.Berger

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Realization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger Cartesian
variable {n : ℕ}

abbrev evaluate (P : PolynomialSpace n) (x : Space n) : ℝ := MvPolynomial.eval x P

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger
open scoped ContDiff Topology InnerProductSpace
variable {n : ℕ}

/-- The round eigenvalue in degree l on S^(n-1). -/
def roundEigenvalue (n l : ℕ) : ℝ := (l:ℝ)*((l:ℝ)+(n:ℝ)-2)

/-- The actual negative Berger Laplacian on the genuine harmonic-polynomial
space. Here c is the horizontal metric coefficient and q the squared Hopf stretch (the manuscript q). -/
def angularOperator (J : ComplexStructure (Fin n)) (l : ℕ) (c q : ℝ) :
    harmonicPolynomials n l →L[ℝ] harmonicPolynomials n l :=
  c⁻¹ • (roundEigenvalue n l • (1 : harmonicPolynomials n l →L[ℝ] harmonicPolynomials n l) +
    (1-(q)⁻¹) • (rotationCLM J l*rotationCLM J l))

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open Module MvPolynomial Matrix Berger Cartesian
open scoped ContDiff
variable {n l : ℕ} {ι : Type*} [Fintype ι]

/-- Coordinates in a fixed basis of actual harmonic polynomials. -/
def coordinates (b : Basis ι ℝ (harmonicPolynomials n l)) :
    harmonicPolynomials n l ≃L[ℝ] (ι → ℝ) := b.equivFun.toContinuousLinearEquiv

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule AngularStream LinearODE Berger Cartesian Pulses
open FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace

variable (L:ℕ) [NeZero L]

/-- A single constructed infinite history, including the thresholds and exact
whole-period equalities, for any prescribed determinant-one simultaneous target. -/
structure Stream (target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ) where
  word : PhysicalWord CS
  j0 : ℕ
  s : ℕ→Fin word.n→ℝ
  admissible : ∀j,s j∈word.admissible
  zero : ∀j,j<j0→s j=0
  packet : ∀j,j0≤j→∀t i,packetStretch (s j) (pulse j) t i∈Icc (1/2:ℝ) (3/2)
  d : ℝ→Fin word.n
  selects : ∀t i,i≠d t→bump i (duration word.n*t)=0
  local_round : ∀t,(∀ᶠu in 𝓝 t,d u=d t) ∨
    (∀ᶠu in 𝓝 t,∀a:Fin word.n→ℝ,unitPacketScalar a u=0)
  qbounds : ∀t,scalar s qstar j0 t∈Icc (1/2:ℝ) 2
  curvature : ∀t,let q:=scalar s qstar j0
    let u:=horizontalSlope mu q
    let v:=logSlope q
    0 ≤ radialRicciNumerator 16 (u t) (v t) (deriv u t) (deriv v t) ∧
    0≤horizontalRicciNumerator 16 (horizontalScale mu q t) (q t) (u t) (v t) (deriv u t) ∧
    0≤verticalRicciNumerator 16 (horizontalScale mu q t) (q t) (u t) (v t) (deriv u t) (deriv v t)
  period : ∀j,j0≤j→∀l:Fin L,∃z:ℝ,z∈Ioo (1/2:ℝ) (3/2) ∧
    (geometry L).transmission word.slot s j0 j l=
      (Real.exp (∫t in time j..time j+pulse j,(geometry L).baseline j l t)*z) •
      (((geometry L).legU (fun l=>d0 l.val) j0 j l+
        (theta l.val) • (geometry L).legV (fun l=>d0 l.val) j0 j l)*(target l:Matrix _ _ ℝ))

variable {L} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
omit [NeZero L]
variable (F:Stream L target)
instance instNeZeroNatNCSWord : NeZero F.word.n := ⟨F.word.n_ne⟩

def q : ℝ→ℝ := scalar F.s qstar F.j0
def c : ℝ→ℝ := horizontalScale mu F.q
def J (t:ℝ) : ComplexStructure (Fin 16) :=
  (globalSlot F.d F.j0 t).elim Jround
    (fun i=>(F.word.slot i).reindex (finSumFinEquiv (m:=8) (n:=8)).symm)

lemma q_pos (t:ℝ) : 0<F.q t := lt_of_lt_of_le (by norm_num) (F.qbounds t).1
lemma q_smooth : ContDiff ℝ ∞ F.q := scalar_smooth F.s qstar F.j0
lemma c_pos (t:ℝ) : 0<F.c t := horizontalScale_pos F.q_pos mu t
lemma c_smooth : ContDiff ℝ ∞ F.c := horizontalScale_smooth F.q_smooth F.q_pos mu
lemma J_local (t:ℝ) : (∀ᶠu in 𝓝 t,F.J u=F.J t) ∨ (∀ᶠu in 𝓝 t,F.q u=1) := by
  rcases globalSlot_local_or_round F.d F.local_round F.s qstar F.j0 t with h|h
  · left;exact h.mono (fun u hu=>by simp only [J,hu])
  · exact Or.inr h
lemma c_center (t:ℝ) (ht:t≤0) : F.c t=1 := horizontalScale_initial F.s F.j0 mu ht

end Stream
end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Pulses
open scoped Topology BigOperators
variable {L:ℕ} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
variable (F:Stream L target)

def legMatrix (j:ℕ) (l:Fin L) : Matrix (Index l.val) (Index l.val) ℝ :=
  (geometry L).legU (fun l=>d0 l.val) F.j0 j l+
    theta l.val • (geometry L).legV (fun l=>d0 l.val) F.j0 j l

def legDiagonal (j:ℕ) (l:Fin L) (i:Index l.val) : ℝ := F.legMatrix j l i i

def slip (j:ℕ) (l:Fin L) : ℝ :=
  if h:F.j0≤j then (F.period j h l).choose else 1

def factor (j:ℕ) (l:Fin L) : ℝ :=
  Real.exp (∫t in time j..time j+pulse j,(geometry L).baseline j l t)*F.slip j l

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling Pulses
open scoped Topology BigOperators InnerProductSpace

abbrev SelectedIndex (l:Fin L) := Fin (selectionCount l)

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE
open scoped Topology ContDiff InnerProductSpace
variable {L:ℕ} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
variable (F:Stream L target)

def A (l:Fin L) : ℝ→H l.val→L[ℝ]H l.val := (geometry L).coefficient F.word.slot F.s F.j0 l
def bound (l:Fin L) : ℝ := (geometry L).bound F.word.slot l

end Stream
end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Angular
open Module Matrix Berger Cartesian LinearODE
open scoped ContDiff Topology
variable {n l : ℕ} {ι : Type*} [Fintype ι]

/-- The genuine center-regular ODE solution in the actual angular polynomial space. -/
def regularValue (J : ℝ → ComplexStructure (Fin n)) (l : ℕ)
    (c q d : ℝ → ℝ) (P : harmonicPolynomials n l) (t : ℝ) : harmonicPolynomials n l :=
  value (fun t => angularOperator (J t) l (c t) (q t)) d l P t

/-- Evaluating the actual global flow as a function on R^n. -/
def regularHarmonic (B : Basis ι ℝ (harmonicPolynomials n l))
    (J : ℝ → ComplexStructure (Fin n)) (c q d : ℝ → ℝ)
    (P : harmonicPolynomials n l) : Space n → ℝ :=
  synthesized l (fun i => evaluate (B i : PolynomialSpace n))
    (fun t => coordinates B (regularValue J l c q d P t))

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Cartesian
open scoped BigOperators
variable {n : ℕ}

/-- Evaluation on the whole open flat core, as an actual function space. -/
def coreEvaluation : PolynomialSpace n →ₗ[ℝ]
    ({x : Space n // squareRadius x < 1} → ℝ) where
  toFun P x := evaluate P x.1
  map_add' P Q := by ext x; simp [evaluate]
  map_smul' c P := by ext x; simp [evaluate]

def coreRestriction : (Space n → ℝ) →ₗ[ℝ]
    ({x : Space n // squareRadius x < 1} → ℝ) where
  toFun f x := f x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Construction

lemma embedding_of_strict_card {A:Type*} [Fintype A] {d:ℕ}
    (h:d<Fintype.card A) : Nonempty (Fin (d+1) ↪ A) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_fin,Nat.succ_eq_add_one] using Nat.succ_le_of_lt h

end HarmonicCounterexample.Construction

end

end OAI
end


