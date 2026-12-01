-- Prove2me | solution 1 for OAI.HarmonicCounterexample.main
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T01:59:48.893515+00:00
-- url     : https://prove2.me/submissions/2f738af9-0d2c-45b0-add6-0b54581b2b58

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
import Definitions.hex_3f.hex_a8.Def_OAIQ534HG011

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Flow
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Construction.indexNontrivial _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma term_continuous {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (x : E) (n : ℕ) :
    Continuous (term A x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := hA.clm_apply ih
    apply continuous_iff_continuousAt.2
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma term_succ_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A x (n+1)) (A t (term A x n t)) t := by
  have hc := hA.clm_apply (term_continuous hA x n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma term_bound {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (n : ℕ) (t : ℝ) :
    ‖term A x n t‖ ≤ ‖x‖ * M^n * |t|^n / (n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    have hc := hA.clm_apply (term_continuous hA x n)
    have hcf (s : ℝ) : ‖A s (term A x n s)‖ ≤
        (‖x‖*M^(n+1)/(n.factorial:ℝ)) * |s|^n := by
      calc
        _ ≤ ‖A s‖ * ‖term A x n s‖ := (A s).le_opNorm _
        _ ≤ M * (‖x‖*M^n*|s|^n/(n.factorial:ℝ)) :=
          mul_le_mul (hb s) (ih s) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring
    change ‖∫ s in (0:ℝ)..t, A s (term A x n s)‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc 0 t, ‖A s (term A x n s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc 0 t,
          (‖x‖*M^(n+1)/(n.factorial:ℝ)) * |s|^n := by
        apply integral_mono_ae
        · exact (hc.intervalIntegrable 0 t).def'.norm
        · exact ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t).def'
        · exact Filter.Eventually.of_forall hcf
      _ = ‖x‖ * M^(n+1) * |t|^(n+1) / ((n+1).factorial:ℝ) := by
        rw [integral_const_mul]
        have hi := integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hi
        rw [hi, Nat.factorial_succ]
        push_cast
        field_simp



lemma term_summable {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    Summable (fun n => term A x n t) := by
  have hs := (Real.summable_pow_div_factorial (M*|t|)).mul_left ‖x‖
  apply hs.of_norm_bounded
  intro n
  simpa only [mul_pow, mul_div_assoc, mul_assoc] using term_bound hA hM hb x n t

lemma flow_eq {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    flow A x t = x + ∑' n, term A x (n+1) t := by
  exact (term_summable hA hM hb x t).tsum_eq_zero_add

omit [CompleteSpace E] in
lemma term_zero (A : ℝ → E →L[ℝ] E) (x : E) :
    ∀ n, term A x (n+1) 0 = 0 := by intros; simp [term]

omit [CompleteSpace E] in
lemma flow_initial (A : ℝ → E →L[ℝ] E) (x : E) : flow A x 0 = x := by
  unfold flow
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => exact term_zero A x n

/-- A global actual solution, before any positivity, transmission or growth estimates. -/
theorem flow_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    HasDerivAt (flow A x) (A t (flow A x t)) t := by
  let R : ℝ := |t|+1
  have hR : 0 < R := by dsimp [R] <;> positivity
  have hu : Summable (fun n => (‖x‖*M)*(M*R)^n/(n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (M*R)).mul_left (‖x‖*M)
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-R) R) :
      ‖A y (term A x n y)‖ ≤ (‖x‖*M)*(M*R)^n/(n.factorial:ℝ) := by
    have hay : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    calc
      _ ≤ ‖A y‖ * ‖term A x n y‖ := (A y).le_opNorm _
      _ ≤ M * (‖x‖*M^n*|y|^n/(n.factorial:ℝ)) :=
        mul_le_mul (hb y) (term_bound hA hM hb x n y) (norm_nonneg _) hM
      _ ≤ M * (‖x‖*M^n*R^n/(n.factorial:ℝ)) := by
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hzero : Summable (fun n => term A x (n+1) 0) := by simp only [term_zero]; exact summable_zero
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => term_succ_hasDerivAt hA x n y) hbound
    (show (0:ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith) hzero ht
  have hmap := (A t).map_tsum (term_summable hA hM hb x t)
  change A t (flow A x t) = _ at hmap
  rw [← hmap] at hd
  have he : flow A x = fun y => x + ∑' n, term A x (n+1) y :=
    funext (flow_eq hA hM hb x)
  have hh := hd.const_add x
  rw [← he] at hh
  exact hh

lemma flow_smooth {A : ℝ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) : ContDiff ℝ ∞ (flow A x) := by
  have hd := flow_hasDerivAt hA.continuous hM hb x
  have hder : deriv (flow A x) = fun t => A t (flow A x t) := funext fun t => (hd t).deriv
  apply contDiff_infty.2
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)
  | succ n ih =>
    rw [show ((n+1:ℕ) : WithTop ℕ∞) = (n:WithTop ℕ∞)+1 by simp, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [hder]
    exact ((contDiff_infty.1 hA) n).clm_apply ih


omit [CompleteSpace E] in
lemma solution_unique {A : ℝ → E →L[ℝ] E} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) {f g : ℝ → E} {t₀ : ℝ}
    (hf : ∀ t, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t, HasDerivAt g (A t (g t)) t) (he : f t₀ = g t₀) : f = g := by
  apply ODE_solution_unique_univ (s := fun _ => Set.univ) (K := ⟨M,hM⟩)
    (fun t => ((A t).lipschitz.weaken (hb t)).lipschitzOnWith)
    (fun t => ⟨hf t, Set.mem_univ _⟩) (fun t => ⟨hg t, Set.mem_univ _⟩) he

lemma flow_add {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x y : E) (t : ℝ) :
    flow A (x+y) t = flow A x t + flow A y t := by
  have hd (s : ℝ) : HasDerivAt (fun s => flow A x s + flow A y s)
      (A s (flow A x s + flow A y s)) s := by
    simpa only [map_add, Pi.add_def] using (flow_hasDerivAt hA hM hb x s).add
      (flow_hasDerivAt hA hM hb y s)
  have hh := solution_unique hM hb (flow_hasDerivAt hA hM hb (x+y)) hd
    (t₀ := 0) (by simp only [flow_initial])
  exact congrFun hh t

lemma flow_smul {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (c : ℝ) (x : E) (t : ℝ) :
    flow A (c • x) t = c • flow A x t := by
  have hd (s : ℝ) : HasDerivAt (fun s => c • flow A x s)
      (A s (c • flow A x s)) s := by
    simpa only [map_smul, Pi.smul_def] using (flow_hasDerivAt hA hM hb x s).const_smul c
  have hh := solution_unique hM hb (flow_hasDerivAt hA hM hb (c • x)) hd
    (t₀ := 0) (by simp only [flow_initial])
  exact congrFun hh t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma block_apply (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) (v : E×E) :
    block A b t v = (v.2, A t v.1 - b t • v.2) := rfl

lemma block_eq (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) :
    block A b t = (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) +
      (ContinuousLinearMap.inr ℝ E E).comp
        ((A t).comp (ContinuousLinearMap.fst ℝ E E) - b t • ContinuousLinearMap.snd ℝ E E) := by
  ext v <;> simp [block]

lemma block_continuous {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) : Continuous (block A b) := by
  simp only [funext (block_eq A b)]
  exact continuous_const.add (continuous_const.clm_comp
    ((hA.clm_comp continuous_const).sub (hb.smul continuous_const)))

lemma block_smooth {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (block A b) := by
  simp only [funext (block_eq A b)]
  exact contDiff_const.add (contDiff_const.clm_comp
    ((hA.clm_comp contDiff_const).sub (hb.smul contDiff_const)))

lemma block_bound {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hA : ∀ t, ‖A t‖ ≤ MA) (hb : ∀ t, |b t| ≤ Mb) (t : ℝ) :
    ‖block A b t‖ ≤ 1+MA+Mb := by
  rw [block, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · exact (ContinuousLinearMap.norm_snd_le ℝ E E).trans (by linarith)
  · calc
      _ ≤ ‖(A t).comp (ContinuousLinearMap.fst ℝ E E)‖ +
            ‖b t • ContinuousLinearMap.snd ℝ E E‖ := norm_sub_le _ _
      _ ≤ ‖A t‖ * ‖ContinuousLinearMap.fst ℝ E E‖ +
            |b t| * ‖ContinuousLinearMap.snd ℝ E E‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (ContinuousLinearMap.opNorm_comp_le (A t) (ContinuousLinearMap.fst ℝ E E)) le_rfl
      _ ≤ MA*1+Mb*1 := by
        exact add_le_add
          (mul_le_mul (hA t) (ContinuousLinearMap.norm_fst_le ℝ E E) (norm_nonneg _) hMA)
          (mul_le_mul (hb t) (ContinuousLinearMap.norm_snd_le ℝ E E) (norm_nonneg _) hMb)
      _ ≤ _ := by linarith

lemma value_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    value A b l x 0 = x := by simp [value, phase, flow_initial]

lemma velocity_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    velocity A b l x 0 = l • x := by simp [velocity, phase, flow_initial]

variable [CompleteSpace E]

lemma value_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (value A b l x) (velocity A b l x t) t := by
  have hd := flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
    (block_bound hMA hMb hAn hbn) (x,l • x) t
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd

lemma velocity_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (velocity A b l x)
      (A t (value A b l x t) - b t • velocity A b l x t) t := by
  have hd := flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
    (block_bound hMA hMb hAn hbn) (x,l • x) t
  exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd

lemma value_smooth {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) :
    ContDiff ℝ ∞ (value A b l x) := by
  exact (ContinuousLinearMap.fst ℝ E E).contDiff.comp
    (flow_smooth (block_smooth hA hb) (by positivity : 0 ≤ 1+MA+Mb)
      (block_bound hMA hMb hAn hbn) (x,l • x))

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact matching to the regular Euclidean solution on the entire negative
logarithmic half-line, obtained by uniqueness rather than an asymptotic ansatz. -/
theorem phase_euclidean_tail {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    {l B : ℝ} (hAi : ∀ t ≤ 0, ∀ v, A t v = (l*(l+B)) • v)
    (hbi : ∀ t ≤ 0, b t = B) (x : E) {t : ℝ} (ht : t ≤ 0) :
    phase A b l x t = Real.exp (l*t) • (x,l • x) := by
  let f : ℝ → E×E := fun s => Real.exp (l*s) • (x,l • x)
  have hd (s : ℝ) : HasDerivAt (phase A b l x)
      (block A b s (phase A b l x s)) s :=
    flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
      (block_bound hMA hMb hAn hbn) (x,l • x) s
  have hf (s : ℝ) : HasDerivAt f ((Real.exp (l*s)*l) • (x,l • x)) s := by
    change HasDerivAt (fun s => Real.exp (l*s) • (x,l • x)) _ s
    convert (((hasDerivAt_id s).const_mul l).exp).smul_const (x,l • x) using 1 <;> first | rfl | simp only [id_eq, mul_one]
  have hfode (s : ℝ) (hs : s ≤ 0) : HasDerivAt f (block A b s (f s)) s := by
    convert hf s using 1
    all_goals try with_reducible_and_instances rfl
    rw [block_apply]
    dsimp only [f, Prod.smul_fst, Prod.smul_snd]
    rw [hAi s hs, hbi s hs]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_smul]
    · simp only [Prod.smul_snd, smul_smul]
      module
  have hunique := ODE_solution_unique_of_mem_Icc_left
    (s := fun _ => Set.univ) (K := ⟨1+MA+Mb, by positivity⟩)
    (a := t) (b := 0)
    (fun s _ => ((block A b s).lipschitz.weaken (block_bound hMA hMb hAn hbn s)).lipschitzOnWith)
    (continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)).continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (continuous_iff_continuousAt.2 (fun s => (hf s).continuousAt)).continuousOn
    (fun s hs => (hfode s hs.2).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (show phase A b l x 0 = f 0 by simp [phase, f, flow_initial])
  exact hunique ⟨le_rfl,ht⟩

lemma value_euclidean_tail {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    {l B : ℝ} (hAi : ∀ t ≤ 0, ∀ v, A t v = (l*(l+B)) • v)
    (hbi : ∀ t ≤ 0, b t = B) (x : E) {t : ℝ} (ht : t ≤ 0) :
    value A b l x t = Real.exp (l*t) • x := by
  exact congrArg Prod.fst (phase_euclidean_tail hA hb hMA hMb hAn hbn hAi hbi x ht)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE

lemma integratingWeight_pos (b : ℝ → ℝ) (t : ℝ) : 0 < integratingWeight b t :=
  Real.exp_pos _

lemma integratingWeight_initial (b : ℝ → ℝ) : integratingWeight b 0 = 1 := by
  simp [integratingWeight]

lemma integratingWeight_deriv {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (integratingWeight b) (integratingWeight b t*b t) t := by
  exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
    hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).exp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

/-- Exact weighted energy identity; no invertibility of the value block is assumed. -/
lemma weighted_energy_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {y z : ℝ → E} {t : ℝ}
    (hy : HasDerivAt y (z t) t)
    (hz : HasDerivAt z (A t (y t)-b t • z t) t) :
    HasDerivAt (fun t => integratingWeight b t * ⟪y t,z t⟫_ℝ)
      (integratingWeight b t*(⟪y t,A t (y t)⟫_ℝ+‖z t‖^2)) t := by
  have hd := (integratingWeight_deriv hb t).fun_mul (hy.inner ℝ hz)
  convert hd using 1 <;> first | rfl |
    (simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] <;> ring)

lemma weighted_energy_monotone {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {y z : ℝ → E}
    (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (A t (y t)-b t • z t) t) :
    Monotone (fun t => integratingWeight b t * ⟪y t,z t⟫_ℝ) := by
  exact monotone_of_hasDerivAt_nonneg (fun t => weighted_energy_deriv hb (hy t) (hz t))
    (fun t => mul_nonneg (integratingWeight_pos b t).le (add_nonneg (hAp t _) (sq_nonneg _)))

/-- Center-regular initial data have a strictly positive pairing for all t≥0.
This rules out conjugate zeros and produces the value-block injectivity. -/
lemma regular_pairing_positive {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {y z : ℝ → E}
    (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (A t (y t)-b t • z t) t)
    {l : ℝ} (hl : 0 < l) (hinit : z 0 = l • y 0) (hne : y 0 ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < ⟪y t,z t⟫_ℝ := by
  have hm := weighted_energy_monotone hb hAp hy hz ht
  dsimp only at hm
  rw [integratingWeight_initial, one_mul, hinit, inner_smul_right,
    real_inner_self_eq_norm_sq] at hm
  have hnorm : 0 < ‖y 0‖^2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  exact (mul_pos_iff_of_pos_left (integratingWeight_pos b t)).1 ((mul_pos hl hnorm).trans_le hm)

variable [CompleteSpace E]

lemma value_nonzero_of_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) : value A b l x t ≠ 0 := by
  have he := regular_pairing_positive hb hAp
    (value_deriv hA hb hMA hMb hAn hbn l x)
    (velocity_deriv hA hb hMA hMb hAn hbn l x) hl
    (by simp only [value_initial, velocity_initial])
    (by simpa only [value_initial] using hx) ht
  intro hh
  rw [hh, inner_zero_left] at he
  exact lt_irrefl _ he

lemma value_linear {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    IsLinearMap ℝ (fun x => value A b l x t) := by
  refine ⟨?_, ?_⟩
  · intro x y
    change (flow (block A b) (x+y,l • (x+y)) t).1 = _
    rw [show (x+y,l • (x+y)) = (x,l • x)+(y,l • y) by simp [smul_add],
      flow_add (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn)]
    rfl
  · intro c x
    change (flow (block A b) (c • x,l • (c • x)) t).1 = _
    rw [show (c • x,l • (c • x)) = c • (x,l • x) by simp [smul_comm l c],
      flow_smul (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn)]
    rfl

lemma value_injective_of_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : Function.Injective (fun x => value A b l x t) := by
  let F : E →ₗ[ℝ] E := (value_linear hA hb hMA hMb hAn hbn l t).mk'
  apply F.ker_eq_bot.1
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  exact value_nonzero_of_nonnegative hA hb hMA hMb hAn hbn hAp hl hne ht hx

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

/-- Symplectic flux cancellation for two actual center-regular solutions. -/
lemma weighted_wronskian_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {u v p q : ℝ → E} {t : ℝ}
    (hA : ∀ x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (A t (u t)-b t • v t) t)
    (hp : HasDerivAt p (q t) t) (hq : HasDerivAt q (A t (p t)-b t • q t) t) :
    HasDerivAt (fun t => integratingWeight b t*(⟪u t,q t⟫_ℝ-⟪v t,p t⟫_ℝ)) 0 t := by
  have hd := (integratingWeight_deriv hb t).fun_mul ((hu.inner ℝ hq).fun_sub (hv.inner ℝ hp))
  convert hd using 1 <;> first | rfl |
    (simp only [inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,starRingEnd_apply,star_trivial,hA] <;> ring)

lemma weighted_wronskian_constant {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hA : ∀ t x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ)
    {u v p q : ℝ → E}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (A t (u t)-b t • v t) t)
    (hp : ∀ t, HasDerivAt p (q t) t) (hq : ∀ t, HasDerivAt q (A t (p t)-b t • q t) t)
    {l : ℝ} (hvi : v 0 = l • u 0) (hqi : q 0 = l • p 0) (t : ℝ) :
    ⟪u t,q t⟫_ℝ = ⟪v t,p t⟫_ℝ := by
  have hc := is_const_of_deriv_eq_zero (fun s =>
    (weighted_wronskian_deriv hb (hA s) (hu s) (hv s) (hp s) (hq s)).differentiableAt)
    (fun s => (weighted_wronskian_deriv hb (hA s) (hu s) (hv s) (hp s) (hq s)).deriv)
  have he := hc t 0
  rw [hvi,hqi,inner_smul_right,inner_smul_left,starRingEnd_apply,star_trivial,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (integratingWeight_pos b t).ne')

variable [CompleteSpace E]

lemma regular_wronskian_zero {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAs : ∀ t x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ)
    (l : ℝ) (x y : E) (t : ℝ) :
    ⟪value A b l x t,velocity A b l y t⟫_ℝ =
      ⟪velocity A b l x t,value A b l y t⟫_ℝ := by
  exact weighted_wronskian_constant (l := l) hb hAs
    (value_deriv hA hb hMA hMb hAn hbn l x) (velocity_deriv hA hb hMA hMb hAn hbn l x)
    (value_deriv hA hb hMA hMb hAn hbn l y) (velocity_deriv hA hb hMA hMb hAn hbn l y)
    (by simp only [velocity_initial,value_initial]) (by simp only [velocity_initial,value_initial]) t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma leftAction_continuous {A : ℝ → E →L[ℝ] E} (hA : Continuous A) : Continuous (leftAction A) :=
  (ContinuousLinearMap.compL ℝ E E E).continuous.comp hA

lemma leftAction_norm_le (A : ℝ → E →L[ℝ] E) (t : ℝ) : ‖leftAction A t‖ ≤ ‖A t‖ := by
  apply le_trans ((ContinuousLinearMap.compL ℝ E E E).le_opNorm (A t))
  exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compL_le ℝ E E E) (norm_nonneg _)).trans_eq (one_mul _)

variable [CompleteSpace E]

lemma operatorValue_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    HasDerivAt (operatorValue A b l) (operatorVelocity A b l t) t :=
  value_deriv (leftAction_continuous hA) hb hMA hMb
    (fun t => (leftAction_norm_le A t).trans (hAn t)) hbn l (ContinuousLinearMap.id ℝ E) t

lemma operatorVelocity_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    HasDerivAt (operatorVelocity A b l)
      (A t * operatorValue A b l t - b t • operatorVelocity A b l t) t :=
  velocity_deriv (leftAction_continuous hA) hb hMA hMb
    (fun t => (leftAction_norm_le A t).trans (hAn t)) hbn l (ContinuousLinearMap.id ℝ E) t

lemma operatorValue_apply_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => operatorValue A b l s x) (operatorVelocity A b l s x) s := by
  simpa only [add_zero,map_zero] using
    (operatorValue_deriv hA hb hMA hMb hAn hbn l s).clm_apply (hasDerivAt_const s x)

lemma operatorVelocity_apply_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => operatorVelocity A b l s x)
      (A s (operatorValue A b l s x)-b s • operatorVelocity A b l s x) s := by
  simpa only [add_zero,map_zero,sub_apply,smul_apply,mul_apply_eq_comp] using
    (operatorVelocity_deriv hA hb hMA hMb hAn hbn l s).clm_apply (hasDerivAt_const s x)

lemma operatorPhase_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => (operatorValue A b l s x,operatorVelocity A b l s x))
      (block A b s (operatorValue A b l s x,operatorVelocity A b l s x)) s := by
  exact (operatorValue_apply_deriv hA hb hMA hMb hAn hbn l x s).prodMk
    (operatorVelocity_apply_deriv hA hb hMA hMb hAn hbn l x s)

omit [CompleteSpace E] in
lemma operatorPhase_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    (operatorValue A b l 0 x,operatorVelocity A b l 0 x) = (x,l • x) := by
  simp only [operatorValue,operatorVelocity,value_initial,velocity_initial,
    ContinuousLinearMap.id_apply,smul_apply]

lemma operatorPhase_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    (operatorValue A b l t x,operatorVelocity A b l t x) = phase A b l x t := by
  have hh : (fun t => (operatorValue A b l t x,operatorVelocity A b l t x)) =
      flow (block A b) (x,l • x) :=
    solution_unique (E := E×E) (A := block A b)
      (f := fun t => (operatorValue A b l t x,operatorVelocity A b l t x))
      (g := flow (block A b) (x,l • x)) (by positivity : 0 ≤ 1+MA+Mb) (block_bound hMA hMb hAn hbn)
      (operatorPhase_deriv hA hb hMA hMb hAn hbn l x)
      (flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn) (x,l • x))
      (t₀ := 0) (by rw [flow_initial]; exact operatorPhase_initial A b l x)
  exact congrFun hh t

lemma operatorValue_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    operatorValue A b l t x = value A b l x t :=
  congrArg Prod.fst (operatorPhase_apply hA hb hMA hMb hAn hbn l x t)

lemma operatorVelocity_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    operatorVelocity A b l t x = velocity A b l x t :=
  congrArg Prod.snd (operatorPhase_apply hA hb hMA hMb hAn hbn l x t)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma operatorValue_isUnit [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : IsUnit (operatorValue A b l t) := by
  have hi : Function.Injective (operatorValue A b l t) := by
    intro x y hxy
    apply value_injective_of_nonnegative hA hb hMA hMb hAn hbn hAp hl ht
    simpa only [operatorValue_apply hA hb hMA hMb hAn hbn] using hxy
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hi, LinearMap.surjective_of_injective hi⟩

omit [CompleteSpace E] in
lemma slope_value {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {l t : ℝ}
    (hV : IsUnit (operatorValue A b l t)) (x : E) :
    slope A b l t (operatorValue A b l t x) = operatorVelocity A b l t x := by
  change ((operatorVelocity A b l t * Ring.inverse (operatorValue A b l t)) *
    operatorValue A b l t) x = _
  rw [mul_assoc,Ring.inverse_mul_cancel _ hV,mul_one]

omit [CompleteSpace E] in
lemma slope_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) :
    slope A b l 0 = l • (1 : E →L[ℝ] E) := by
  simp only [slope,operatorValue,operatorVelocity,value_initial,velocity_initial]
  change (l • (1 : E →L[ℝ] E)) * Ring.inverse 1 = _
  simp

lemma slope_symmetric {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAs : ∀ t x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ) (l t : ℝ)
    (hV : IsUnit (operatorValue A b l t)) : (slope A b l t).IsSymmetric := by
  intro x y
  obtain ⟨u,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 x
  obtain ⟨v,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 y
  change ⟪slope A b l t (operatorValue A b l t u),operatorValue A b l t v⟫_ℝ =
    ⟪operatorValue A b l t u,slope A b l t (operatorValue A b l t v)⟫_ℝ
  rw [slope_value hV,slope_value hV]
  simp only [operatorValue_apply hA hb hMA hMb hAn hbn,
    operatorVelocity_apply hA hb hMA hMb hAn hbn]
  exact (regular_wronskian_zero hA hb hMA hMb hAn hbn hAs l u v t).symm

lemma slope_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hV : IsUnit (operatorValue A b l t)) (x : E) : 0 ≤ ⟪x,slope A b l t x⟫_ℝ := by
  obtain ⟨u,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 x
  rw [slope_value hV]
  simp only [operatorValue_apply hA hb hMA hMb hAn hbn,
    operatorVelocity_apply hA hb hMA hMb hAn hbn]
  by_cases hu : u = 0
  · subst u
    have hv := (value_linear hA hb hMA hMb hAn hbn l t).mk'.map_zero
    change value A b l 0 t = 0 at hv
    rw [hv,inner_zero_left]
  · exact (regular_pairing_positive hb hAp
      (value_deriv hA hb hMA hMb hAn hbn l u)
      (velocity_deriv hA hb hMA hMb hAn hbn l u) hl
      (by simp only [value_initial,velocity_initial])
      (by simpa only [value_initial] using hu) ht).le

lemma clm_inverse_deriv {V : ℝ → E →L[ℝ] E} {W : E →L[ℝ] E} {t : ℝ}
    (hV : IsUnit (V t)) (hD : HasDerivAt V W t) :
    HasDerivAt (fun s => Ring.inverse (V s))
      (-(Ring.inverse (V t) * W * Ring.inverse (V t))) t := by
  obtain ⟨v,hv⟩ := hV
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑v⁻¹) (↑v⁻¹)) (V t) :=
    hv ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) v
  have hd := hf.comp_hasDerivAt t hD
  simpa only [Function.comp_def,neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,← hv,Ring.inverse_unit] using hd

lemma slope_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ)
    (hV : IsUnit (operatorValue A b l t)) :
    HasDerivAt (slope A b l)
      (A t - b t • slope A b l t - slope A b l t * slope A b l t) t := by
  have hd := (operatorVelocity_deriv hA hb hMA hMb hAn hbn l t).mul
    (clm_inverse_deriv hV (operatorValue_deriv hA hb hMA hMb hAn hbn l t))
  have he : (A t * operatorValue A b l t - b t • operatorVelocity A b l t) *
      Ring.inverse (operatorValue A b l t) + operatorVelocity A b l t *
      -(Ring.inverse (operatorValue A b l t) * operatorVelocity A b l t *
        Ring.inverse (operatorValue A b l t)) =
      A t - b t • slope A b l t - slope A b l t * slope A b l t := by
    rw [sub_mul,smul_mul_assoc,mul_assoc,Ring.mul_inverse_cancel _ hV,mul_one]
    simp only [slope,mul_neg,mul_assoc,sub_eq_add_neg]
  exact he ▸ hd

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Set

/-- A genuine integrating-factor comparison on the half-line. -/
lemma integrating_factor_nonnegative (p f f' : ℝ → ℝ) (hp : Continuous p)
    (hf : ∀ t,HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hineq : ∀ t,0 ≤ t → 0 ≤ f' t+p t*f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  let Q := fun s => ∫ u in (0:ℝ)..s,p u
  have hQ (s : ℝ) : HasDerivAt Q (p s) s :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 s)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  have hd (s : ℝ) : HasDerivAt (fun u => f u*Real.exp (Q u))
      ((f' s+p s*f s)*Real.exp (Q s)) s := by
    apply ((hf s).mul (hQ s).exp).congr_deriv
    ring
  have hm : MonotoneOn (fun u => f u*Real.exp (Q u)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)).continuousOn
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => mul_nonneg (hineq s (interior_subset hs)) (Real.exp_pos _).le)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  have hQ0 : Q 0=0 := by simp [Q]
  change f 0*Real.exp (Q 0) ≤ f t*Real.exp (Q t) at h
  rw [hQ0,Real.exp_zero,mul_one] at h
  exact nonneg_of_mul_nonneg_left (h0.trans h) (Real.exp_pos _)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Damping
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma orthogonalMatrix_apply (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) (i j : ι) :
    orthogonalMatrix b T i j=(b.repr (T (b j))) i := by
  simp only [orthogonalMatrix,LinearMap.coe_toContinuousLinearMap',orthogonalMatrixLinear,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe,OrthonormalBasis.coe_toBasis_repr_apply]

lemma orthogonalMatrix_mulVec (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) (x : E) :
    (orthogonalMatrix b T).mulVec (fun i => b.repr x i)=fun i => b.repr (T x) i := by
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap x
  change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).mulVec
    (fun i => b.toBasis.repr x i)=(fun i => b.toBasis.repr (T x) i)
  exact h

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_deriv_of_ne_zero {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (⟪f t,f'⟫_ℝ/‖f t‖) t := by
  have h := hf.norm_sq.sqrt (sq_pos_of_pos (norm_pos_iff.2 h0)).ne'
  simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using h

/-- The norm has the sharp right upper slope, including at its zeros. -/
lemma dissipative_norm_slope {f f' : ℝ → E} {r : ℝ → ℝ} {c t : ℝ}
    (hf : HasDerivAt f (f' t) t)
    (he : ⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+r t*‖f t‖)
    (hz : f t = 0 → ‖f' t‖ ≤ r t) :
    ∀ z, -c*‖f t‖+r t < z → ∃ᶠ s in 𝓝[>] t,
      (s-t)⁻¹*(‖f s‖-‖f t‖) < z := by
  intro z hz'
  by_cases h0 : f t = 0
  · have hh : ‖f' t‖ < z := by
      have := hz h0
      simpa only [h0,norm_zero,mul_zero,zero_add] using lt_of_le_of_lt this (by simpa [h0] using hz')
    exact hf.hasDerivWithinAt.liminf_right_slope_norm_le hh
  · have hh : ⟪f t,f' t⟫_ℝ/‖f t‖ ≤ -c*‖f t‖+r t := by
      apply (div_le_iff₀ (norm_pos_iff.2 h0)).2
      nlinarith
    simpa only [_root_.slope,smul_eq_mul,vsub_eq_sub] using
      (norm_deriv_of_ne_zero hf h0).hasDerivWithinAt.liminf_right_slope_le (hh.trans_lt hz')

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma damped_gronwall_bound {x M γ t : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hγ : 0 < γ) (ht : 0 ≤ t) :
    gronwallBound x (-γ) M t ≤ x+M/γ := by
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hγ.ne')]
  dsimp only
  have hExp : Real.exp (-γ*t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hExp₀ := Real.exp_pos (-γ*t)
  have h1 : x*Real.exp (-γ*t) ≤ x := by nlinarith
  have he : M/(-γ)*(Real.exp (-γ*t)-1)=M/γ*(1-Real.exp (-γ*t)) := by ring
  rw [he]
  have h2 : M/γ*(1-Real.exp (-γ*t)) ≤ M/γ := by
    have hnon : 0 ≤ M/γ := div_nonneg hM hγ.le
    nlinarith
  linarith

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Variation
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.harmonicTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma actual_value_round_core {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    {l B : ℝ} (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {t : ℝ} (ht : t ≤ 0) :
    operatorValue A p l t=Real.exp (l*t) • (1 : E →L[ℝ] E) := by
  ext x
  simpa only [smul_apply,one_apply_eq_self,
    operatorValue_apply hA hp hMA hMp hAn hpn] using
    value_euclidean_tail hA hp hMA hMp hAn hpn hAc hpc x ht

/-- No hidden assumption of a globally invertible value evolution: positivity
proves invertibility forward, and the exact Euclidean tail proves it backward. -/
lemma actual_value_unit_all_time {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) (t : ℝ) : IsUnit (operatorValue A p l t) := by
  rcases le_total 0 t with ht | ht
  · exact operatorValue_isUnit hA hp hMA hMp hAn hpn hAp hl ht
  · rw [actual_value_round_core hA hp hMA hMp hAn hpn hAc hpc ht]
    simpa using IsUnit.smul (Units.mk0 (Real.exp (l*t)) (Real.exp_ne_zero _))
      (isUnit_one : IsUnit (1 : E →L[ℝ] E))

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local-in-time integrated damping. A constant exterior extension is applied
only to the scalar integrand, not to the differentiable unknown. Consequently
no artificial globally nonsingular comparison Riccati solution is required. -/
theorem dissipative_integral_on {f f' : ℝ → E} {r : ℝ → ℝ} {c a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b,HasDerivAt f (f' t) t)
    (hr : ContinuousOn r (Icc a b))
    (he : ∀ t ∈ Icc a b,⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+r t*‖f t‖)
    (hz : ∀ t ∈ Icc a b,f t=0 → ‖f' t‖ ≤ r t) :
    c*(∫ t in a..b,‖f t‖) ≤ ‖f a‖-‖f b‖+∫ t in a..b,r t := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  let R := IccExtend hab (fun t : Icc a b => r t-c*‖f t‖)
  have hR : Continuous R := continuous_IccExtend_iff.2
    (continuousOn_iff_continuous_domRestrict.1 (hr.sub (continuousOn_const.mul hfc.norm)))
  have hReq (t : ℝ) (ht : t ∈ Icc a b) : R t=r t-c*‖f t‖ := IccExtend_of_mem hab _ ht
  let B := fun t => ‖f a‖+∫ s in a..t,R s
  have hB (t : ℝ) : HasDerivAt B (R t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable _ _)
      hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt).const_add _
  have hh : ‖f b‖ ≤ B b := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary hfc.norm
      (show ‖f a‖ ≤ B a by simp [B])
      (continuous_iff_continuousAt.2 (fun t => (hB t).continuousAt)).continuousOn
      (fun t _ => (hB t).hasDerivWithinAt) _ ⟨hab,le_rfl⟩
    intro t ht z htz
    have hct : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
    rw [hReq t hct] at htz
    simpa only [_root_.slope,smul_eq_mul,vsub_eq_sub] using
      dissipative_norm_slope (hf t hct) (he t hct) (hz t hct) z (by linarith)
  dsimp only [B] at hh
  have hI : (∫ t in a..b,R t)=∫ t in a..b,r t-c*‖f t‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hReq t (by simpa only [uIcc_of_le hab] using ht)
  have hcint : ContinuousOn (fun t => c*‖f t‖) (Icc a b) :=
    continuousOn_const.mul hfc.norm
  rw [hI,intervalIntegral.integral_sub
    (hr.intervalIntegrable_of_Icc hab)
    (hcint.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul] at hh
  linarith

/-- The sharp exponential bound only uses derivatives ON the pulse interval. -/
theorem dissipative_gronwall_on {f f' : ℝ → E} {c M a b : ℝ}
    (hf : ∀ t ∈ Icc a b,HasDerivAt f (f' t) t)
    (he : ∀ t ∈ Icc a b,⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+M*‖f t‖)
    (hz : ∀ t ∈ Icc a b,f t=0 → ‖f' t‖ ≤ M) :
    ∀ t ∈ Icc a b,‖f t‖ ≤ gronwallBound ‖f a‖ (-c) M (t-a) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  apply le_gronwallBound_of_liminf_deriv_right_le hfc.norm _ le_rfl (fun _ _ => le_rfl)
  intro t ht
  exact dissipative_norm_slope (r := fun _ => M) (hf t ⟨ht.1,ht.2.le⟩)
    (he t ⟨ht.1,ht.2.le⟩) (hz t ⟨ht.1,ht.2.le⟩)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ScalarODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Construction.indexNontrivial _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set
/-- Positive scalar initial value cannot cross zero: the equation itself
makes y*y' nonnegative and y² nondecreasing. -/
lemma scalar_value_positive {A p y v : ℝ → ℝ} (hp : Continuous p)
    (hA : ∀ t,0 ≤ t → 0 ≤ A t)
    (hy : ∀ t,HasDerivAt y (v t) t)
    (hv : ∀ t,HasDerivAt v (A t*y t-p t*v t) t)
    (hy0 : 0 < y 0) (hv0 : 0 ≤ v 0) {t : ℝ} (ht : 0 ≤ t) :
    y 0 ≤ y t ∧ 0 < y t := by
  have hpair : ∀ t,0 ≤ t → 0 ≤ y t*v t := by
    intro s hs
    apply integrating_factor_nonnegative p (fun t => y t*v t)
      (fun t => v t*v t+y t*(A t*y t-p t*v t)) hp
      (fun t => (hy t).mul (hv t)) (mul_nonneg hy0.le hv0) _ hs
    intro u hu
    have h := mul_nonneg (hA u hu) (sq_nonneg (y u))
    nlinarith [sq_nonneg (v u)]
  have hd (t : ℝ) : HasDerivAt (fun s => y s^2) (2*y t*v t) t := by
    simpa using (hy t).fun_pow 2
  have hm : MonotoneOn (fun s => y s^2) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => by have h := hpair t (interior_subset ht);nlinarith)
  have hsq (s : ℝ) (hs : 0 ≤ s) : y 0^2 ≤ y s^2 :=
    hm (by simp) hs hs
  have hpos : 0 < y t := by
    by_contra hn
    have hc : ContinuousOn y (Icc 0 t) := (continuous_iff_continuousAt.2 (fun s => (hy s).continuousAt)).continuousOn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc
      (show (0:ℝ) ∈ Icc (y t) (y 0) from ⟨le_of_not_gt hn,hy0.le⟩)
    have h := hsq s hs.1
    rw [he] at h
    nlinarith
  exact ⟨by have h := hsq t ht;nlinarith,hpos⟩

lemma scalarPhase_init (A p : ℝ → ℝ) (a b : ℝ) : scalarPhase A p a b 0=(a,b) :=
  flow_initial _ _

lemma scalarPhase_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (scalarPhase A p a b)
      ((scalarPhase A p a b t).2,
        A t*(scalarPhase A p a b t).1-p t*(scalarPhase A p a b t).2) t := by
  have hAc : Continuous (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) :=
    (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hA
  have hAb (t : ℝ) : ‖ContinuousLinearMap.mul ℝ ℝ (A t)‖ ≤ MA :=
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (by simpa only [Real.norm_eq_abs] using hAn t)
  exact flow_hasDerivAt (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
    (block_bound hMA hMp hAb hpn) (a,b) t

lemma scalarPhase_value_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (fun s => (scalarPhase A p a b s).1) (scalarPhase A p a b t).2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (scalarPhase_deriv hA hp hMA hMp hAn hpn a b t)

lemma scalarPhase_velocity_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (fun s => (scalarPhase A p a b s).2)
      (A t*(scalarPhase A p a b t).1-p t*(scalarPhase A p a b t).2) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (scalarPhase_deriv hA hp hMA hMp hAn hpn a b t)

lemma scalarPhase_linear {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    (scalarPhase A p a b t).1=a*scalarU A p t+b*scalarV A p t := by
  have hAc : Continuous (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) :=
    (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hA
  have hAb (t : ℝ) : ‖ContinuousLinearMap.mul ℝ ℝ (A t)‖ ≤ MA :=
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (by simpa only [Real.norm_eq_abs] using hAn t)
  have hinit : (a,b)=a • (1,0)+b • (0,1) := by ext <;> simp
  unfold scalarPhase scalarU scalarV
  rw [hinit,flow_add (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
    (block_bound hMA hMp hAb hpn),
    flow_smul (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
      (block_bound hMA hMp hAb hpn),
    flow_smul (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
      (block_bound hMA hMp hAb hpn)]
  rfl

/-- Positivity is proved for the actual propagation columns, not imposed as
an assumption. The estimate is independent of the length of the leg. -/
theorem actual_scalar_leg_nonnegative {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ scalarU A p t ∧ 0 ≤ scalarV A p t := by
  have hpos (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
      a ≤ (scalarPhase A p a b t).1 ∧ 0 < (scalarPhase A p a b t).1 := by
    simpa only [scalarPhase_init] using scalar_value_positive hp hAp
      (scalarPhase_value_deriv hA hp hMA hMp hAn hpn a b)
      (scalarPhase_velocity_deriv hA hp hMA hMp hAn hpn a b)
      (by simpa only [scalarPhase_init] using ha)
      (by simpa only [scalarPhase_init] using hb) ht
  have hu : 1 ≤ scalarU A p t := (hpos 1 0 (by norm_num) (by norm_num)).1
  refine ⟨hu,?_⟩
  by_contra hn
  have hv : scalarV A p t < 0 := lt_of_not_ge hn
  let e := -scalarV A p t/(2*scalarU A p t)
  have hue : 0 < scalarU A p t := lt_of_lt_of_le (by norm_num) hu
  have he : 0 < e := div_pos (neg_pos.2 hv) (mul_pos (by norm_num) hue)
  have hh := (hpos e 1 he (by norm_num)).2
  rw [scalarPhase_linear hA hp hMA hMp hAn hpn] at hh
  have heval : e*scalarU A p t = -scalarV A p t/2 := by
    dsimp only [e]
    field_simp
  rw [heval,one_mul] at hh
  linarith

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE

lemma scalarBaseline_init (A p : ℝ → ℝ) (θ : ℝ) : scalarBaseline A p θ 0=θ := by
  simp only [scalarBaseline,scalarPhase_init,div_one]

lemma actual_scalar_baseline_positive {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ (scalarPhase A p 1 θ t).1 ∧ 0 ≤ scalarBaseline A p θ t := by
  have hy := scalarPhase_value_deriv hA hp hMA hMp hAn hpn 1 θ
  have hv := scalarPhase_velocity_deriv hA hp hMA hMp hAn hpn 1 θ
  have hpos (s : ℝ) (hs : 0 ≤ s) : 1 ≤ (scalarPhase A p 1 θ s).1 := by
    simpa only [scalarPhase_init] using
      (scalar_value_positive hp hAp hy hv (by simp [scalarPhase_init])
        (by simpa only [scalarPhase_init] using hθ) hs).1
  have hn : 0 ≤ (scalarPhase A p 1 θ t).2 := by
    apply integrating_factor_nonnegative p _ _ hp hv
      (by simpa only [scalarPhase_init] using hθ) _ ht
    intro s hs
    have h := mul_nonneg (hAp s hs) (le_trans (by norm_num : (0:ℝ) ≤ 1) (hpos s hs))
    nlinarith
  exact ⟨hpos t ht,div_nonneg hn (le_trans (by norm_num) (hpos t ht))⟩

lemma actual_scalar_baseline_deriv {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (scalarBaseline A p θ)
      (A t-p t*scalarBaseline A p θ t-(scalarBaseline A p θ t)^2) t := by
  have hn : (scalarPhase A p 1 θ t).1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (actual_scalar_baseline_positive hA hp hMA hMp hAn hpn hAp hθ ht).1)
  apply ((scalarPhase_velocity_deriv hA hp hMA hMp hAn hpn 1 θ t).div
    (scalarPhase_value_deriv hA hp hMA hMp hAn hpn 1 θ t) hn).congr_deriv
  dsimp only [scalarBaseline]
  field_simp


/-- The exact baseline remains uniformly close to the limiting positive root.
The estimate has no pulse-duration factor, and is independent of all current
control parameters and of incoming matrix Riccati data. -/
theorem actual_scalar_baseline_close {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ γ M T : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hpl : ∀ t ∈ Set.Icc 0 T,γ ≤ p t)
    (hF : ∀ t ∈ Set.Icc 0 T,|A t-p t*θ-θ^2| ≤ M) :
    ∀ t ∈ Set.Icc 0 T,|scalarBaseline A p θ t-θ| ≤ M/γ := by
  let v := scalarBaseline A p θ
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun s => v s-θ) ((A t-p t*θ-θ^2)-(p t+v t+θ)*(v t-θ)) t := by
    apply ((actual_scalar_baseline_deriv hA hp hMA hMp hAn hpn hAp hθ ht.1).sub_const θ).congr_deriv
    dsimp only [v] <;> ring
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ⟪v t-θ,(A t-p t*θ-θ^2)-(p t+v t+θ)*(v t-θ)⟫_ℝ ≤
        -γ*‖v t-θ‖^2+M*‖v t-θ‖ := by
    have hv := (actual_scalar_baseline_positive hA hp hMA hMp hAn hpn hAp hθ ht.1).2
    change 0 ≤ v t at hv
    have hc : γ ≤ p t+v t+θ := by linarith [hpl t ht]
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (v t-θ))
    have hf : (v t-θ)*(A t-p t*θ-θ^2) ≤ M*|v t-θ| := by
      calc
        _ ≤ |(v t-θ)*(A t-p t*θ-θ^2)| := le_abs_self _
        _ = |v t-θ| *|A t-p t*θ-θ^2| := abs_mul _ _
        _ ≤ |v t-θ| *M := mul_le_mul_of_nonneg_left (hF t ht) (abs_nonneg _)
        _ = _ := mul_comm _ _
    simp only [RCLike.inner_apply,conj_trivial,Real.norm_eq_abs,sq_abs]
    nlinarith
  have hz (t : ℝ) (ht : t ∈ Set.Icc 0 T) (h : v t-θ=0) :
      ‖(A t-p t*θ-θ^2)-(p t+v t+θ)*(v t-θ)‖ ≤ M := by
    simpa only [h,mul_zero,sub_zero,Real.norm_eq_abs] using hF t ht
  intro t ht
  have hh := dissipative_gronwall_on hd he hz t ht
  have hzero : v 0-θ=0 := by simp only [v,scalarBaseline_init,sub_self]
  rw [hzero,norm_zero,sub_zero] at hh
  have hb := damped_gronwall_bound (le_refl (0:ℝ)) hM hγ ht.1
  simpa only [zero_add,Real.norm_eq_abs] using hh.trans hb

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set

/-- The exact source scalar baseline, forced by B/a(t)^2, deviates from
its limiting root by O(delta), uniformly in the pulse length. -/
theorem berger_scalar_baseline_close {α p : ℝ → ℝ}
    (hα : Continuous α) (hp : Continuous p)
    {M Mp B β p₀ θ γ δ T : ℝ}
    (hM : 0 ≤ M) (hMp : 0 ≤ Mp) (hθ : 0 ≤ θ) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hαn : ∀ t,|α t| ≤ M) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ α t*B) (hroot : β*B-p₀*θ-θ^2=0)
    (hscale : ∀ t ∈ Icc 0 T,|α t-β| ≤ δ)
    (hpt : ∀ t ∈ Icc 0 T,|p t-p₀| ≤ δ)
    (hpl : ∀ t ∈ Icc 0 T,γ ≤ p t) :
    ∀ t ∈ Icc 0 T,|scalarBaseline (fun s => α s*B) p θ t-θ| ≤
      ((|B|+|θ|)/γ)*δ := by
  have hAB (t : ℝ) : |α t*B| ≤ M*|B| := by rw [abs_mul];gcongr;exact hαn t
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) :
      |α t*B-p t*θ-θ^2| ≤ (|B|+|θ|)*δ := by
    have he : α t*B-p t*θ-θ^2=(α t-β)*B-(p t-p₀)*θ := by nlinarith [hroot]
    rw [he]
    calc
      _ ≤ |(α t-β)*B|+|(p t-p₀)*θ| := abs_sub _ _
      _ = |α t-β| *|B|+|p t-p₀| *|θ| := by rw [abs_mul,abs_mul]
      _ ≤ δ*|B|+δ*|θ| := by gcongr;exact hscale t ht;exact hpt t ht
      _ = _ := by ring
  have hh := actual_scalar_baseline_close (hα.mul continuous_const) hp
    (show 0 ≤ M*|B| by positivity) hMp hAB hpn hAp hθ hγ
    (show 0 ≤ (|B|+|θ|)*δ by positivity) hpl hF
  intro t ht
  exact (hh t ht).trans_eq (by ring)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Transmission
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Construction.indexNontrivial _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open MeasureTheory
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma orthogonalMatrix_injective (b : OrthonormalBasis ι ℝ E) :
    Function.Injective (orthogonalMatrix b) := by
  intro T U h
  ext x
  apply b.repr.injective
  apply PiLp.ext
  intro i
  have hT := congrFun (orthogonalMatrix_mulVec b T x) i
  have hU := congrFun (orthogonalMatrix_mulVec b U x) i
  rw [h] at hT
  exact hT.symm.trans hU

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set MeasureTheory

/-- The bounded exact positive scalar from local attainment has a UNIFORM
logarithm cost. It cannot become exponentially small along histories. -/
lemma bounded_target_log {c : ℝ} (hc : c ∈ Ioo (1/2:ℝ) (3/2)) :
    |Real.log c| ≤ Real.log 2 := by
  have hc₀ : 0 < c := by linarith [hc.1]
  rw [abs_le]
  constructor
  · have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hc.1.le
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub] at h
    exact h
  · exact Real.log_le_log hc₀ (by linarith [hc.2])

lemma lifted_target_log {I c V T : ℝ} (hc : c ∈ Ioo (1/2:ℝ) (3/2))
    (hI : |I| ≤ V*T) :
    0 < Real.exp I*c ∧ |Real.log (Real.exp I*c)| ≤ V*T+Real.log 2 := by
  have hc₀ : 0 < c := by linarith [hc.1]
  refine ⟨mul_pos (Real.exp_pos _) hc₀,?_⟩
  rw [Real.log_mul (Real.exp_ne_zero _) hc₀.ne',Real.log_exp]
  exact (abs_add_le _ _).trans (add_le_add hI (bounded_target_log hc))

/-- Actual scalar PB baseline integrated log cost. The constant precedes all
pulse histories and lengths; no value of an unproved scalar ODE is supplied. -/
theorem actual_baseline_log_cost {α p : ℝ → ℝ}
    (hα : Continuous α) (hp : Continuous p)
    {M Mp B β p₀ θ γ δ T : ℝ}
    (hM : 0 ≤ M) (hMp : 0 ≤ Mp) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hαn : ∀ t,|α t| ≤ M) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ α t*B) (hroot : β*B-p₀*θ-θ^2=0)
    (hscale : ∀ t ∈ Icc 0 T,|α t-β| ≤ δ)
    (hpt : ∀ t ∈ Icc 0 T,|p t-p₀| ≤ δ)
    (hpl : ∀ t ∈ Icc 0 T,γ ≤ p t) :
    |∫ t in (0:ℝ)..T,scalarBaseline (fun s => α s*B) p θ t| ≤
      (θ+((|B|+|θ|)/γ)*δ)*T := by
  let v := scalarBaseline (fun s => α s*B) p θ
  have hn (s : ℝ) : |α s*B| ≤ M*|B| := by rw [abs_mul];gcongr;exact hαn s
  have hvc : ContinuousOn v (Icc 0 T) := fun t ht =>
    (actual_scalar_baseline_deriv (hα.mul continuous_const) hp
      (by positivity) hMp hn hpn hAp hθ ht.1).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : |v t| ≤ θ+((|B|+|θ|)/γ)*δ := by
    have hv := berger_scalar_baseline_close hα hp hM hMp hθ hγ hδ hαn hpn hAp
      hroot hscale hpt hpl t ht
    have he := abs_add_le (v t-θ) θ
    rw [sub_add_cancel,abs_of_nonneg hθ] at he
    linarith
  have hvi : IntervalIntegrable v volume 0 T := hvc.intervalIntegrable_of_Icc hT
  calc
    _ ≤ ∫ t in (0:ℝ)..T,|v t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := v) hT
    _ ≤ ∫ _ in (0:ℝ)..T,θ+((|B|+|θ|)/γ)*δ :=
      intervalIntegral.integral_mono_on hT hvi.norm intervalIntegrable_const hbound
    _ = _ := by rw [intervalIntegral.integral_const];simp only [sub_zero,smul_eq_mul] <;> ring

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Berger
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

namespace HarmonicCounterexample.Berger

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

lemma tensor_radial {u v : ι → ℝ}
    (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) (c q : ℝ) :
    tensor u v c q *ᵥ u = u := by
  have hvu : v ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  simp only [tensor, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, hu, hvu, MulOpposite.op_one,
    MulOpposite.op_zero, one_smul, zero_smul, smul_zero, add_zero]
  rw [← add_smul]
  simp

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

lemma radius_nonneg {n : ℕ} (x : Coord n) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma norm_le_radius {n : ℕ} (x : Coord n) : ‖x‖ ≤ radius x := by
  apply (pi_norm_le_iff_of_nonneg (radius_nonneg x)).2
  intro i
  have hi : x i * x i ≤ squareRadius x :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hr := radius_sq x
  rw [Real.norm_eq_abs]
  apply (abs_le).2
  constructor <;> nlinarith [radius_nonneg x]

/-- Euclidean radial sublevels are genuinely compact in the Cartesian space. -/
lemma radius_sublevel_compact {n : ℕ} (R : ℝ) : IsCompact {x : Coord n | radius x ≤ R} := by
  apply (isCompact_closedBall (0 : Coord n) R).of_isClosed_subset
  · exact isClosed_le radius_continuous continuous_const
  · intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_radius x).trans hx

lemma exp_logRadius {n : ℕ} {x : Coord n} (hx : x ≠ 0) :
    Real.exp (logRadius x) = radius x := by
  rw [logRadius_eq_log_radius x, Real.exp_log (radius_pos hx)]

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

lemma bergerMetric_euclidean {n : ℕ} (c q : ℝ → ℝ)
    (J : ℝ → ComplexStructure (Fin n))
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (hcp : ∀ t, 0 < c t) (hqp : ∀ t, 0 < q t)
    (hJ : ∀ t, (∀ᶠ s in 𝓝 t, J s = J t) ∨ (∀ᶠ s in 𝓝 t, q s = 1))
    {T : ℝ} (hc0 : ∀ t ≤ T, c t = 1) (hq0 : ∀ t ≤ T, q t = 1) :
    EuclideanNearOrigin (bergerMetric c q J hc hq hcp hqp hJ hc0 hq0) := by
  refine ⟨Real.exp T, Real.exp_pos T, ?_⟩
  intro x hx
  apply rawCoefficient_euclidean c q J hc0 hq0
  have hs : radius x ^ 2 < Real.exp T ^ 2 := by
    rw [radius_sq]
    simpa only [squareRadius, dotProduct, pow_two] using hx
  nlinarith [radius_nonneg x, Real.exp_pos T]

/-- The radial unit eigenvalue is exact, not just a uniform comparison. -/
lemma rawCoefficient_radial {n : ℕ} (c q : ℝ → ℝ)
    (J : ℝ → ComplexStructure (Fin n)) (x : Coord n) :
    rawCoefficient c q J x *ᵥ x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hr : radius x • radialUnit x = x := by
      rw [radialUnit, smul_smul, mul_inv_cancel₀ (radius_pos hx).ne', one_smul]
    conv_lhs => arg 2; rw [← hr]
    rw [Matrix.mulVec_smul, rawCoefficient, ite_eq_right hx,
      tensor_radial (radialUnit_unit hx) (radial_hopf_orthogonal _ _), hr]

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

namespace HarmonicCounterexample
open Matrix
variable {n : ℕ}

lemma coordDeriv_add {f h : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordDeriv i (fun y => f y + h y) x = coordDeriv i f x + coordDeriv i h x := by
  simp only [coordDeriv, fderiv_fun_add hf hh, _root_.add_apply]

lemma coordDeriv_sub {f h : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordDeriv i (fun y => f y - h y) x = coordDeriv i f x - coordDeriv i h x := by
  simp only [coordDeriv, fderiv_fun_sub hf hh, _root_.sub_apply]

lemma coordDeriv_mul {f h : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordDeriv i (fun y => f y * h y) x =
      f x * coordDeriv i h x + h x * coordDeriv i f x := by
  simp only [coordDeriv, fderiv_fun_mul hf hh, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]

lemma coordDeriv_const (c : ℝ) (x : Space n) (i : Fin n) :
    coordDeriv i (fun _ => c) x = 0 := by simp [coordDeriv]

lemma coordDeriv_coordinate (x : Space n) (i j : Fin n) :
    coordDeriv i (fun y => y j) x = (1 : Matrix (Fin n) (Fin n) ℝ) j i := by
  rw [coordDeriv, (hasFDerivAt_apply j x).fderiv]
  simp [ContinuousLinearMap.proj_apply, Pi.single_apply, Matrix.one_apply]

lemma coordDeriv_sum {κ : Type*} (s : Finset κ) {f : κ → Space n → ℝ} {x : Space n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    coordDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordDeriv i (f k) x := by
  simp only [coordDeriv, fderiv_fun_sum hf, _root_.sum_apply]

lemma coordDeriv_linear (M : Matrix (Fin n) (Fin n) ℝ) (x : Space n) (i j : Fin n) :
    coordDeriv i (fun y => (M *ᵥ y) j) x = M j i := by
  calc
    _ = ∑ k : Fin n, coordDeriv i (fun y : Space n => M j k * y k) x :=
      coordDeriv_sum Finset.univ (f := fun k y => M j k * y k)
        (fun k _ => (differentiableAt_const _).mul
          (hasFDerivAt_apply k x).differentiableAt) i
    _ = _ := by
      simp only [coordDeriv_mul (differentiableAt_const _) (hasFDerivAt_apply _ _).differentiableAt,
        coordDeriv_const, coordDeriv_coordinate, mul_zero, add_zero, Matrix.one_apply]
      simp

lemma coordDeriv_congr {f h : Space n → ℝ} {x : Space n}
    (hf : f =ᶠ[𝓝 x] h) (i : Fin n) : coordDeriv i f x = coordDeriv i h x := by
  rw [coordDeriv, coordDeriv, hf.fderiv_eq]

lemma coordDeriv_chain {f : Space n → ℝ} {h : ℝ → ℝ} {x : Space n} {h' : ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : HasDerivAt h h' (f x)) (i : Fin n) :
    coordDeriv i (fun y => h (f y)) x = h' * coordDeriv i f x := by
  change (fderiv ℝ (h ∘ f) x) (Pi.single i 1) = _
  rw [(hh.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, coordDeriv]

lemma coordDeriv_inv {f : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) (i : Fin n) :
    coordDeriv i (fun y => (f y)⁻¹) x = -(f x ^ 2)⁻¹ * coordDeriv i f x := by
  exact coordDeriv_chain hf (hasDerivAt_inv h0) i

lemma coordDeriv_div {f h : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (h0 : h x ≠ 0) (i : Fin n) :
    coordDeriv i (fun y => f y / h y) x =
      (h x * coordDeriv i f x-f x * coordDeriv i h x)/(h x)^2 := by
  simp only [div_eq_mul_inv]
  rw [coordDeriv_mul (h := fun y => (h y)⁻¹) hf (hh.inv h0), coordDeriv_inv hh h0]
  field_simp
  ring

lemma coordDeriv_pow {f : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (m : ℕ) (i : Fin n) :
    coordDeriv i (fun y => (f y)^m) x = (m:ℝ)*(f x)^(m-1)*coordDeriv i f x := by
  exact coordDeriv_chain hf (hasDerivAt_pow m (f x)) i

end HarmonicCounterexample

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Curvature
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

namespace HarmonicCounterexample.Berger
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ComplexStructure.square_mulVec (J : ComplexStructure ι) (u : ι → ℝ) :
    J.matrix *ᵥ (J.matrix *ᵥ u) = -u := by
  rw [Matrix.mulVec_mulVec, J.square, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma ComplexStructure.trace_zero (J : ComplexStructure ι) : J.matrix.trace = 0 := by
  have h := congrArg Matrix.trace J.skew
  rw [Matrix.trace_transpose, Matrix.trace_neg] at h
  linarith

lemma ComplexStructure.dot_skew (J : ComplexStructure ι) (u v : ι → ℝ) :
    (J.matrix *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (J.matrix *ᵥ v)) := by
  calc
    _ = (J.matrixᵀ *ᵥ v) ⬝ᵥ u := by
      rw [dotProduct_comm, dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = _ := by rw [J.skew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

omit [DecidableEq ι] in
lemma trace_rank_mul (u v : ι → ℝ) (A : Matrix ι ι ℝ) :
    (Matrix.vecMulVec u v * A).trace = v ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

omit [DecidableEq ι] in
lemma trace_mul_rank (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (A * Matrix.vecMulVec u v).trace = v ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

lemma connectionMatrix_trace (J : ComplexStructure ι) (x u : ι → ℝ)
    (a b c d e f : ℝ) :
    (connectionMatrix J x a b c d e f u).trace =
      (a*((Fintype.card ι:ℝ)+1)+b+(c+d)*(x ⬝ᵥ x)+f)*(x ⬝ᵥ u) := by
  simp only [connectionMatrix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_vecMulVec, J.trace_zero, J.preserves_dot, J.orthogonal_radial,
    smul_eq_mul, dotProduct_comm (J.matrix *ᵥ x) x, mul_zero, add_zero,
    dotProduct_comm u x]
  ring

/-- Exact quadratic connection trace, the difficult algebraic part of Ricci.
No dimension-specific computation or assumed Gauss/Codazzi formula is used. -/
lemma connectionMatrix_trace_product (J : ComplexStructure ι) (x u v : ι → ℝ)
    (a b c d e f : ℝ) :
    (connectionMatrix J x a b c d e f u *
      connectionMatrix J x a b c d e f v).trace =
    2*a*b*(x ⬝ᵥ x)*(u ⬝ᵥ v) +
    ((2*a+b+c*(x ⬝ᵥ x))^2 + (a+d*(x ⬝ᵥ x)+f)^2 +
      ((Fintype.card ι:ℝ)-2)*a^2-2*a*b)*(x ⬝ᵥ u)*(x ⬝ᵥ v) +
    (2*(a+d*(x ⬝ᵥ x)+f)*(b+e*(x ⬝ᵥ x)-2*f) -
      ((Fintype.card ι:ℝ)-2)*f^2-2*a*b)*
        ((J.matrix *ᵥ x) ⬝ᵥ u)*((J.matrix *ᵥ x) ⬝ᵥ v) := by
  simp only [connectionMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    one_mul, mul_one, Matrix.trace_one, Matrix.trace_vecMulVec, J.trace_zero,
    trace_mul_rank, trace_rank_mul, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, J.square,
    Matrix.trace_neg, J.square_mulVec, J.preserves_dot,
    J.orthogonal_radial, dotProduct_neg, mul_zero, zero_mul, add_zero,
    zero_add, dotProduct_comm (J.matrix *ᵥ x) x, dotProduct_comm u x,
    dotProduct_comm v x, dotProduct_comm u v,
    dotProduct_comm u (J.matrix *ᵥ x), dotProduct_comm v (J.matrix *ᵥ x)]
  have hux := J.dot_skew x u
  have hvx := J.dot_skew x v
  simp only [hux, hvx]
  ring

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

lemma ComplexStructure.diagonal_zero (J : ComplexStructure (Fin n)) (i : Fin n) :
    J.matrix i i = 0 := by
  have h := congrFun (congrFun J.skew i) i
  change J.matrix i i = -J.matrix i i at h
  linarith

lemma ComplexStructure.entry_skew (J : ComplexStructure (Fin n)) (i j : Fin n) :
    J.matrix j i = -J.matrix i j := congrFun (congrFun J.skew i) j

lemma ComplexStructure.sum_x_entry (J : ComplexStructure (Fin n)) (x : Space n) (i : Fin n) :
    (∑ k, x k * J.matrix k i) = -(J.matrix *ᵥ x) i := by
  simp only [J.entry_skew i, mul_neg]
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma ComplexStructure.sum_w_entry (J : ComplexStructure (Fin n)) (x : Space n) (i : Fin n) :
    (∑ k, (J.matrix *ᵥ x) k * J.matrix k i) = x i := by
  rw [J.sum_x_entry]
  simp [J.square_mulVec]

lemma ComplexStructure.sum_entries (J : ComplexStructure (Fin n)) (i j : Fin n) :
    (∑ k, J.matrix k i * J.matrix k j) = (1 : Mat n) i j := by
  exact congrFun (congrFun J.orthogonal i) j

lemma connectionCoeff_eq_matrix (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (k i j : Fin n) :
    connectionCoeff J x a b c d e f k i j =
      connectionMatrix J x a b c d e f (Pi.single i 1) k j := by
  simp only [connectionMatrix, connectionCoeff, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, dotProduct_single_one, Matrix.mulVec_single,
    Matrix.one_apply, Pi.single_apply]
  have hji : (if i = j then (1:ℝ) else 0) = (if j = i then (1:ℝ) else 0) := by
    simp only [eq_comm]
  simp only [hji, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_one]
  change _ = _ + f * (J.matrix k i * (J.matrix *ᵥ x) j) + _
  ring

lemma connectionCoeff_trace (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (i : Fin n) :
    (∑ k, connectionCoeff J x a b c d e f k i k) =
      (a*((n:ℝ)+1)+b+(c+d)*(x ⬝ᵥ x)+f)*x i := by
  simp only [connectionCoeff_eq_matrix]
  change (connectionMatrix J x a b c d e f (Pi.single i 1)).trace = _
  rw [connectionMatrix_trace]
  simp

lemma connectionCoeff_inner_trace (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (i j : Fin n) :
    (∑ k, ∑ l, connectionCoeff J x a b c d e f l i k *
      connectionCoeff J x a b c d e f k j l) =
    2*a*b*(x ⬝ᵥ x)*(1:Mat n) i j+
    ((2*a+b+c*(x ⬝ᵥ x))^2+(a+d*(x ⬝ᵥ x)+f)^2+
      ((n:ℝ)-2)*a^2-2*a*b)*x i*x j+
    (2*(a+d*(x ⬝ᵥ x)+f)*(b+e*(x ⬝ᵥ x)-2*f)-
      ((n:ℝ)-2)*f^2-2*a*b)*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  simp only [connectionCoeff_eq_matrix]
  rw [Finset.sum_comm]
  change (connectionMatrix J x a b c d e f (Pi.single i 1) *
    connectionMatrix J x a b c d e f (Pi.single j 1)).trace = _
  rw [connectionMatrix_trace_product]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

lemma coordDeriv_radialSquare (x : Space n) (i : Fin n) :
    coordDeriv i (fun y : Space n => y ⬝ᵥ y) x = 2*x i := by
  change coordDeriv i (fun y : Space n => ∑ k, y k * y k) x = _
  rw [coordDeriv_sum Finset.univ (f := fun k y => y k * y k)
    (fun k _ => (hasFDerivAt_apply k x).differentiableAt.mul
      (hasFDerivAt_apply k x).differentiableAt)]
  simp [coordDeriv_mul (hasFDerivAt_apply _ _).differentiableAt
    (hasFDerivAt_apply _ _).differentiableAt, coordDeriv_coordinate, Matrix.one_apply,
    Finset.sum_add_distrib]
  ring

lemma differentiableAt_linear_entry (M : Mat n) (x : Space n) (i : Fin n) :
    DifferentiableAt ℝ (fun y => (M *ᵥ y) i) x := by
  change DifferentiableAt ℝ (fun y => ∑ j, M i j * y j) x
  fun_prop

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

lemma divergence_delta_radial {p : Space n → ℝ} {x : Space n} {pd : ℝ}
    (hp : DifferentiableAt ℝ p x) (hpd : ∀ i, coordDeriv i p x = pd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => p y * (y i*(1:Mat n) k j+y j*(1:Mat n) k i)) x) =
      2*p x*(1:Mat n) i j+2*pd*x i*x j := by
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_add,
    coordDeriv_const, coordDeriv_coordinate, hpd, mul_zero]
  simp only [Matrix.one_apply]
  simp [Finset.sum_add_distrib, mul_add, add_mul, eq_comm]
  split_ifs <;> ring

lemma divergence_radial_delta {p : Space n → ℝ} {x : Space n} {pd : ℝ}
    (hp : DifferentiableAt ℝ p x) (hpd : ∀ i, coordDeriv i p x = pd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => p y * y k * (1:Mat n) i j) x) =
      ((n:ℝ)*p x+pd*(x ⬝ᵥ x))*(1:Mat n) i j := by
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_const,
    coordDeriv_coordinate, hpd, mul_zero, zero_add, Matrix.one_apply_eq, mul_one]
  calc
    _ = ∑ k, ((1:Mat n) i j*p x + pd*(1:Mat n) i j*(x k*x k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      change _ + pd*(1:Mat n) i j*(x ⬝ᵥ x) = _
      ring

lemma divergence_radial_cubic {p : Space n → ℝ} {x : Space n} {pd : ℝ}
    (hp : DifferentiableAt ℝ p x) (hpd : ∀ i, coordDeriv i p x = pd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => p y * y k * y i * y j) x) =
      (pd*(x ⬝ᵥ x)+((n:ℝ)+2)*p x)*x i*x j := by
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_coordinate,
    hpd, Matrix.one_apply_eq, mul_one]
  calc
    _ = ∑ k, (p x*x i*x j + (pd*x i*x j)*(x k*x k) +
        (p x*x j)*((1:Mat n) i k*x k) + (p x*x i)*((1:Mat n) j k*x k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
      change _ + pd*x i*x j*(x ⬝ᵥ x) + _ + _ = _
      simp only [Finset.mem_univ, ite_true, if_true]
      ring

lemma divergence_hopf_mixed (J : ComplexStructure (Fin n))
    {p : Space n → ℝ} {x : Space n} {pd : ℝ}
    (hp : DifferentiableAt ℝ p x) (hpd : ∀ i, coordDeriv i p x = pd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => p y * (J.matrix *ᵥ y) k *
      (y i*(J.matrix *ᵥ y) j+y j*(J.matrix *ᵥ y) i)) x) =
      2*p x*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j-2*p x*x i*x j := by
  have hJ (k : Fin n) := differentiableAt_linear_entry J.matrix x k
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_add,
    coordDeriv_coordinate, coordDeriv_linear, hpd, J.diagonal_zero, mul_zero, zero_add]
  calc
    _ = ∑ k, ((pd*(x i*(J.matrix *ᵥ x) j+x j*(J.matrix *ᵥ x) i))*
        (x k*(J.matrix *ᵥ x) k) +
      (p x*(J.matrix *ᵥ x) j)*((1:Mat n) i k*(J.matrix *ᵥ x) k) +
      (p x*(J.matrix *ᵥ x) i)*((1:Mat n) j k*(J.matrix *ᵥ x) k) +
      (p x*x i)*(J.matrix j k*(J.matrix *ᵥ x) k) +
      (p x*x j)*(J.matrix i k*(J.matrix *ᵥ x) k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change pd*_*(x ⬝ᵥ (J.matrix *ᵥ x)) + _ + _ +
        (p x*x i)*(J.matrix *ᵥ (J.matrix *ᵥ x)) j +
        (p x*x j)*(J.matrix *ᵥ (J.matrix *ᵥ x)) i = _
      rw [J.orthogonal_radial, J.square_mulVec]
      simp only [mul_zero, zero_add, Pi.neg_apply, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]
      ring

lemma divergence_hopf_cubic (J : ComplexStructure (Fin n))
    {p : Space n → ℝ} {x : Space n} {pd : ℝ}
    (hp : DifferentiableAt ℝ p x) (hpd : ∀ i, coordDeriv i p x = pd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => p y * y k *
      (J.matrix *ᵥ y) i*(J.matrix *ᵥ y) j) x) =
      (pd*(x ⬝ᵥ x)+((n:ℝ)+2)*p x)*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  have hJ (k : Fin n) := differentiableAt_linear_entry J.matrix x k
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_coordinate,
    coordDeriv_linear, hpd, Matrix.one_apply_eq, mul_one]
  calc
    _ = ∑ k, (p x*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j +
      (pd*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j)*(x k*x k) +
      (p x*(J.matrix *ᵥ x) j)*(J.matrix i k*x k) +
      (p x*(J.matrix *ᵥ x) i)*(J.matrix j k*x k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      change _ + _*(x ⬝ᵥ x) + _*(J.matrix *ᵥ x) i + _*(J.matrix *ᵥ x) j = _
      ring

lemma divergence_hopf_linear (J : ComplexStructure (Fin n))
    {p : Space n → ℝ} {x : Space n} {pd : ℝ}
    (hp : DifferentiableAt ℝ p x) (hpd : ∀ i, coordDeriv i p x = pd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => p y *
      ((J.matrix *ᵥ y) j*J.matrix k i+(J.matrix *ᵥ y) i*J.matrix k j)) x) =
      -2*p x*(1:Mat n) i j-2*pd*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  have hJ (k : Fin n) := differentiableAt_linear_entry J.matrix x k
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_add, coordDeriv_const,
    coordDeriv_linear, hpd, mul_zero, zero_add]
  calc
    _ = ∑ k, ((pd*(J.matrix *ᵥ x) j)*(x k*J.matrix k i) +
      (pd*(J.matrix *ᵥ x) i)*(x k*J.matrix k j) -
      p x*(J.matrix k i*J.matrix k j)-p x*(J.matrix k i*J.matrix k j)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [J.entry_skew k j, J.entry_skew k i]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      rw [J.sum_entries, J.sum_x_entry, J.sum_x_entry]
      ring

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

lemma connectionCoeff_radial_contraction (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (i j : Fin n) :
    (∑ k, connectionCoeff J x a b c d e f k i j * x k) =
      b*(x ⬝ᵥ x)*(1:Mat n) i j+(2*a+c*(x ⬝ᵥ x))*x i*x j+
        (e*(x ⬝ᵥ x)-2*f)*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  calc
    _ = ∑ k, ((a*x i)*((1:Mat n) k j*x k)+(a*x j)*((1:Mat n) k i*x k)+
        (b*(1:Mat n) i j+c*x i*x j+e*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j)*(x k*x k)+
        (d*(x i*(J.matrix *ᵥ x) j+x j*(J.matrix *ᵥ x) i))*(x k*(J.matrix *ᵥ x) k)+
        (f*(J.matrix *ᵥ x) j)*(x k*J.matrix k i)+
        (f*(J.matrix *ᵥ x) i)*(x k*J.matrix k j)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [connectionCoeff]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [J.sum_x_entry, J.sum_x_entry]
      change _ + _ + _*(x ⬝ᵥ x) + _*(x ⬝ᵥ (J.matrix *ᵥ x)) + _ + _ = _
      rw [J.orthogonal_radial]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, if_true, mul_zero, add_zero]
      ring

lemma connectionCoeff_outer_trace (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (i j : Fin n) :
    (∑ k, ∑ l, connectionCoeff J x a b c d e f k i j *
      connectionCoeff J x a b c d e f l k l) =
    (a*((n:ℝ)+1)+b+(c+d)*(x ⬝ᵥ x)+f)*
      (b*(x ⬝ᵥ x)*(1:Mat n) i j+(2*a+c*(x ⬝ᵥ x))*x i*x j+
        (e*(x ⬝ᵥ x)-2*f)*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j) := by
  simp only [← Finset.mul_sum, connectionCoeff_trace]
  rw [show (∑ k, connectionCoeff J x a b c d e f k i j *
      ((a*((n:ℝ)+1)+b+(c+d)*(x ⬝ᵥ x)+f)*x k)) =
    (a*((n:ℝ)+1)+b+(c+d)*(x ⬝ᵥ x)+f)*
      ∑ k, connectionCoeff J x a b c d e f k i j*x k by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring]
  rw [connectionCoeff_radial_contraction]

lemma connectionCoeff_differentiableAt (J : ComplexStructure (Fin n))
    {a b c d e f : Space n → ℝ} {x : Space n}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (he : DifferentiableAt ℝ e x) (hf : DifferentiableAt ℝ f x)
    (k i j : Fin n) :
    DifferentiableAt ℝ (fun y => connectionCoeff J y (a y) (b y) (c y) (d y) (e y) (f y) k i j) x := by
  have hJ (l : Fin n) := differentiableAt_linear_entry J.matrix x l
  unfold connectionCoeff
  fun_prop

lemma connectionCoeff_divergence (J : ComplexStructure (Fin n))
    {a b c d e f : Space n → ℝ} {x : Space n} {ad bd cd dd ed fd : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (he : DifferentiableAt ℝ e x) (hf : DifferentiableAt ℝ f x)
    (had : ∀ i, coordDeriv i a x = ad*x i) (hbd : ∀ i, coordDeriv i b x = bd*x i)
    (hcd : ∀ i, coordDeriv i c x = cd*x i) (hdd : ∀ i, coordDeriv i d x = dd*x i)
    (hed : ∀ i, coordDeriv i e x = ed*x i) (hfd : ∀ i, coordDeriv i f x = fd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv k (fun y => connectionCoeff J y (a y) (b y) (c y) (d y) (e y) (f y) k i j) x) =
      (2*a x+(n:ℝ)*b x+bd*(x ⬝ᵥ x)-2*f x)*(1:Mat n) i j+
      (2*ad+cd*(x ⬝ᵥ x)+((n:ℝ)+2)*c x-2*d x)*x i*x j+
      (2*d x+ed*(x ⬝ᵥ x)+((n:ℝ)+2)*e x-2*fd)*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  have hJ (l : Fin n) := differentiableAt_linear_entry J.matrix x l
  simp only [connectionCoeff]
  simp (disch := fun_prop) only [coordDeriv_add, Finset.sum_add_distrib]
  rw [divergence_delta_radial ha had, divergence_radial_delta hb hbd,
    divergence_radial_cubic hc hcd, divergence_hopf_mixed J hd hdd,
    divergence_hopf_cubic J he hed, divergence_hopf_linear J hf hfd]
  ring

lemma connectionCoeff_trace_derivative (J : ComplexStructure (Fin n))
    {a b c d e f : Space n → ℝ} {x : Space n} {ad bd cd dd fd : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (he : DifferentiableAt ℝ e x) (hf : DifferentiableAt ℝ f x)
    (had : ∀ i, coordDeriv i a x = ad*x i) (hbd : ∀ i, coordDeriv i b x = bd*x i)
    (hcd : ∀ i, coordDeriv i c x = cd*x i) (hdd : ∀ i, coordDeriv i d x = dd*x i)
    (hfd : ∀ i, coordDeriv i f x = fd*x i)
    (i j : Fin n) :
    (∑ k, coordDeriv j (fun y => connectionCoeff J y (a y) (b y) (c y) (d y) (e y) (f y) k i k) x) =
      (a x*((n:ℝ)+1)+b x+(c x+d x)*(x ⬝ᵥ x)+f x)*(1:Mat n) i j+
      (ad*((n:ℝ)+1)+bd+(cd+dd)*(x ⬝ᵥ x)+2*(c x+d x)+fd)*x i*x j := by
  rw [← coordDeriv_sum Finset.univ (fun k _ => connectionCoeff_differentiableAt J ha hb hc hd he hf k i k)]
  have hsum : (fun y => ∑ k, connectionCoeff J y (a y) (b y) (c y) (d y) (e y) (f y) k i k) =
      (fun y => (a y*((n:ℝ)+1)+b y+(c y+d y)*(y ⬝ᵥ y)+f y)*y i) := by
    funext y
    exact connectionCoeff_trace J y _ _ _ _ _ _ i
  rw [hsum]
  have hs : DifferentiableAt ℝ (fun y : Space n => y ⬝ᵥ y) x := by
    unfold dotProduct
    fun_prop
  simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_add, coordDeriv_const,
    coordDeriv_radialSquare, coordDeriv_coordinate, had, hbd, hcd, hdd, hfd, mul_zero,
    zero_add]
  ring

/-- Ricci computed from the exact Christoffel ansatz on a neighbourhood.
This theorem uses the frozen coordinate definition of `ricci` verbatim. -/
theorem ricci_of_connectionCoeff (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {a b c d e f : Space n → ℝ} {x : Space n} {ad bd cd dd ed fd : ℝ}
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel g y k i j =
      connectionCoeff J y (a y) (b y) (c y) (d y) (e y) (f y) k i j)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (he : DifferentiableAt ℝ e x) (hf : DifferentiableAt ℝ f x)
    (had : ∀ i, coordDeriv i a x = ad*x i) (hbd : ∀ i, coordDeriv i b x = bd*x i)
    (hcd : ∀ i, coordDeriv i c x = cd*x i) (hdd : ∀ i, coordDeriv i d x = dd*x i)
    (hed : ∀ i, coordDeriv i e x = ed*x i) (hfd : ∀ i, coordDeriv i f x = fd*x i)
    (i j : Fin n) :
    let S := x ⬝ᵥ x
    let T := a x*((n:ℝ)+1)+b x+(c x+d x)*S+f x
    let Td := ad*((n:ℝ)+1)+bd+(cd+dd)*S+2*(c x+d x)+fd
    ricci g x i j =
      (2*a x+(n:ℝ)*b x+bd*S-2*f x-T+T*b x*S-2*a x*b x*S)*(1:Mat n) i j+
      (2*ad+cd*S+((n:ℝ)+2)*c x-2*d x-Td+T*(2*a x+c x*S)-
        ((2*a x+b x+c x*S)^2+(a x+d x*S+f x)^2+((n:ℝ)-2)*(a x)^2-2*a x*b x))*x i*x j+
      (2*d x+ed*S+((n:ℝ)+2)*e x-2*fd+T*(e x*S-2*f x)-
        (2*(a x+d x*S+f x)*(b x+e x*S-2*f x)-((n:ℝ)-2)*(f x)^2-2*a x*b x))*
          (J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  dsimp only
  have hval := hΓ.self_of_nhds
  have hdiff (l k i j : Fin n) : coordDeriv l (fun y => christoffel g y k i j) x =
      coordDeriv l (fun y => connectionCoeff J y (a y) (b y) (c y) (d y) (e y) (f y) k i j) x :=
    coordDeriv_congr (hΓ.mono fun y hy => hy k i j) l
  simp only [ricci, hval, hdiff, Finset.sum_sub_distrib]
  rw [connectionCoeff_divergence J ha hb hc hd he hf had hbd hcd hdd hed hfd,
    connectionCoeff_trace_derivative J ha hb hc hd he hf had hbd hcd hdd hfd,
    connectionCoeff_outer_trace, connectionCoeff_inner_trace]
  ring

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

lemma polarTensor_inverse (J : ComplexStructure ι) {x : ι → ℝ}
    (hx : x ⬝ᵥ x ≠ 0) {A D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    (polarTensor J x A D)⁻¹ = polarTensor J x A⁻¹ D⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hwx : (J.matrix *ᵥ x) ⬝ᵥ x = 0 := by
    rw [dotProduct_comm, J.orthogonal_radial]
  simp only [polarTensor, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec,
    J.orthogonal_radial, hwx, J.preserves_dot, zero_smul, Matrix.vecMulVec_zero,
    smul_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma polarTensor_mulVec (J : ComplexStructure ι) (x v : ι → ℝ) (A D : ℝ) :
    polarTensor J x A D *ᵥ v =
      A • v+(((1-A)/(x ⬝ᵥ x))*(x ⬝ᵥ v)) • x+
        (((D-A)/(x ⬝ᵥ x))*((J.matrix *ᵥ x) ⬝ᵥ v)) • (J.matrix *ᵥ x) := by
  simp only [polarTensor, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  ring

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

/-- First-kind Levi-Civita calculation, directly from coordinate derivatives. -/
lemma firstKind_rawPolar (J : ComplexStructure (Fin n))
    {A B C : Space n → ℝ} {x : Space n} {Ad Bd Cd : ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hC : DifferentiableAt ℝ C x)
    (hAd : ∀ i, coordDeriv i A x = Ad*x i)
    (hBd : ∀ i, coordDeriv i B x = Bd*x i)
    (hCd : ∀ i, coordDeriv i C x = Cd*x i)
    (l i j : Fin n) :
    (1/2:ℝ)*(coordDeriv i (fun y => rawPolarEntry J A B C y j l) x+
      coordDeriv j (fun y => rawPolarEntry J A B C y i l) x-
      coordDeriv l (fun y => rawPolarEntry J A B C y i j) x) =
      lowerConnectionCoeff J x (B x) (C x) Ad Bd Cd l i j := by
  have hJ (k : Fin n) := differentiableAt_linear_entry J.matrix x k
  simp only [rawPolarEntry]
  simp (disch := fun_prop) only [coordDeriv_add, coordDeriv_mul, coordDeriv_const,
    coordDeriv_coordinate, coordDeriv_linear, hAd, hBd, hCd, mul_zero, zero_add]
  simp only [lowerConnectionCoeff, J.entry_skew i j, J.entry_skew l i,
    J.entry_skew l j, Matrix.one_apply]
  have hji : (if j=i then (1:ℝ) else 0) = (if i=j then (1:ℝ) else 0) := by
    simp only [eq_comm]
  have hli : (if l=i then (1:ℝ) else 0) = (if i=l then (1:ℝ) else 0) := by
    simp only [eq_comm]
  have hlj : (if l=j then (1:ℝ) else 0) = (if j=l then (1:ℝ) else 0) := by
    simp only [eq_comm]
  simp only [hji, hli, hlj]
  ring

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

lemma lowerConnection_radial (J : ComplexStructure (Fin n)) (x : Space n)
    (B C Ad Bd Cd : ℝ) (i j : Fin n) :
    x ⬝ᵥ (fun l => lowerConnectionCoeff J x B C Ad Bd Cd l i j) =
      (Ad+Bd*(x ⬝ᵥ x)/2)*x i*x j+(B-Ad/2)*(x ⬝ᵥ x)*(1:Mat n) i j-
        (Cd*(x ⬝ᵥ x)/2+2*C)*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  change (∑ l, x l*lowerConnectionCoeff J x B C Ad Bd Cd l i j) = _
  calc
    _ = ∑ l, ((Ad*x i/2)*((1:Mat n) j l*x l)+(Ad*x j/2)*((1:Mat n) i l*x l)+
      ((B-Ad/2)*(1:Mat n) i j+Bd*x i*x j/2-Cd*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j/2)*(x l*x l)+
      (Cd/2*(x i*(J.matrix *ᵥ x) j+x j*(J.matrix *ᵥ x) i))*(x l*(J.matrix *ᵥ x) l)+
      (C*(J.matrix *ᵥ x) j)*(x l*J.matrix l i)+
      (C*(J.matrix *ᵥ x) i)*(x l*J.matrix l j)) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [lowerConnectionCoeff]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [J.sum_x_entry, J.sum_x_entry]
      change _ + _ + _*(x ⬝ᵥ x) + _*(x ⬝ᵥ (J.matrix *ᵥ x)) + _ + _ = _
      rw [J.orthogonal_radial]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, if_true, mul_zero, add_zero]
      ring

lemma lowerConnection_hopf (J : ComplexStructure (Fin n)) (x : Space n)
    (B C Ad Bd Cd : ℝ) (i j : Fin n) :
    (J.matrix *ᵥ x) ⬝ᵥ (fun l => lowerConnectionCoeff J x B C Ad Bd Cd l i j) =
      (Ad/2+Cd*(x ⬝ᵥ x)/2+C)*(x i*(J.matrix *ᵥ x) j+x j*(J.matrix *ᵥ x) i) := by
  change (∑ l, (J.matrix *ᵥ x) l*lowerConnectionCoeff J x B C Ad Bd Cd l i j) = _
  calc
    _ = ∑ l, ((Ad*x i/2)*((1:Mat n) j l*(J.matrix *ᵥ x) l)+
      (Ad*x j/2)*((1:Mat n) i l*(J.matrix *ᵥ x) l)+
      ((B-Ad/2)*(1:Mat n) i j+Bd*x i*x j/2-Cd*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j/2)*
        (x l*(J.matrix *ᵥ x) l)+
      (Cd/2*(x i*(J.matrix *ᵥ x) j+x j*(J.matrix *ᵥ x) i))*
        ((J.matrix *ᵥ x) l*(J.matrix *ᵥ x) l)+
      (C*(J.matrix *ᵥ x) j)*((J.matrix *ᵥ x) l*J.matrix l i)+
      (C*(J.matrix *ᵥ x) i)*((J.matrix *ᵥ x) l*J.matrix l j)) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [lowerConnectionCoeff]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [J.sum_w_entry, J.sum_w_entry]
      change _ + _ + _*(x ⬝ᵥ (J.matrix *ᵥ x)) +
        _*((J.matrix *ᵥ x) ⬝ᵥ (J.matrix *ᵥ x)) + _ + _ = _
      rw [J.orthogonal_radial, J.preserves_dot]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, if_true, mul_zero, add_zero]
      ring

/-- Raising the first-kind expression gives exactly the six invariant scalar
coefficients; this is an algebra theorem, not a curvature assumption. -/
lemma raise_lowerConnection (J : ComplexStructure (Fin n)) (x : Space n)
    (hx : x ⬝ᵥ x ≠ 0) (A D B C Ad Bd Cd : ℝ) (k i j : Fin n) :
    (∑ l, polarTensor J x A⁻¹ D⁻¹ k l*lowerConnectionCoeff J x B C Ad Bd Cd l i j) =
    connectionCoeff J x (Ad/(2*A)) (B-Ad/2)
      (Ad*(1-A⁻¹)/(x ⬝ᵥ x)+Bd/2)
      (Ad*(D⁻¹-A⁻¹)/(2*(x ⬝ᵥ x))+Cd/(2*D)+C*(D⁻¹-A⁻¹)/(x ⬝ᵥ x))
      (-Cd/2-2*C*(1-A⁻¹)/(x ⬝ᵥ x)) (C/A) k i j := by
  change (polarTensor J x A⁻¹ D⁻¹ *ᵥ
    (fun l => lowerConnectionCoeff J x B C Ad Bd Cd l i j)) k = _
  rw [polarTensor_mulVec, lowerConnection_radial, lowerConnection_hopf]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lowerConnectionCoeff,
    connectionCoeff, div_eq_mul_inv, _root_.mul_inv_rev]
  have h₁ : (1:Mat n) j k = (1:Mat n) k j := by simp [Matrix.one_apply, eq_comm]
  have h₂ : (1:Mat n) i k = (1:Mat n) k i := by simp [Matrix.one_apply, eq_comm]
  rw [h₁, h₂]
  generalize A⁻¹ = Ai
  generalize D⁻¹ = Di
  field_simp [hx]
  ring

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

/-- The actual Levi-Civita connection is computed from locally given Cartesian
metric entries. The only assumptions are differentiability and the polar tensor
identities, not any curvature or connection formula. -/
theorem christoffel_of_rawPolar (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {A B C : Space n → ℝ} {x : Space n} {D Ad Bd Cd : ℝ}
    (hcoeff : ∀ᶠ y in 𝓝 x, ∀ i j, g.coeff y i j = rawPolarEntry J A B C y i j)
    (hx : x ⬝ᵥ x ≠ 0) (hA0 : A x ≠ 0) (hD0 : D ≠ 0)
    (hBval : B x = (1-A x)/(x ⬝ᵥ x)) (hCval : C x = (D-A x)/(x ⬝ᵥ x))
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hC : DifferentiableAt ℝ C x)
    (hAd : ∀ i, coordDeriv i A x = Ad*x i)
    (hBd : ∀ i, coordDeriv i B x = Bd*x i)
    (hCd : ∀ i, coordDeriv i C x = Cd*x i)
    (k i j : Fin n) :
    christoffel g x k i j =
    connectionCoeff J x (Ad/(2*A x)) (B x-Ad/2)
      (Ad*(1-(A x)⁻¹)/(x ⬝ᵥ x)+Bd/2)
      (Ad*(D⁻¹-(A x)⁻¹)/(2*(x ⬝ᵥ x))+Cd/(2*D)+C x*(D⁻¹-(A x)⁻¹)/(x ⬝ᵥ x))
      (-Cd/2-2*C x*(1-(A x)⁻¹)/(x ⬝ᵥ x)) (C x/A x) k i j := by
  have hval := hcoeff.self_of_nhds
  have hgx : g.coeff x = polarTensor J x (A x) D := by
    ext l v
    rw [hval, rawPolarEntry, hBval, hCval]
    simp only [polarTensor, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hdiff (l i j : Fin n) :
      coordDeriv l (fun y => g.coeff y i j) x =
      coordDeriv l (fun y => rawPolarEntry J A B C y i j) x :=
    coordDeriv_congr (hcoeff.mono fun y hy => hy i j) l
  unfold christoffel
  rw [hgx, polarTensor_inverse J hx hA0 hD0]
  simp only [hdiff]
  calc
    _ = ∑ l, polarTensor J x (A x)⁻¹ D⁻¹ k l *
        ((1/2:ℝ)*(coordDeriv i (fun y => rawPolarEntry J A B C y j l) x+
          coordDeriv j (fun y => rawPolarEntry J A B C y i l) x-
          coordDeriv l (fun y => rawPolarEntry J A B C y i j) x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      simp only [firstKind_rawPolar J hA hB hC hAd hBd hCd]
      exact raise_lowerConnection J x hx _ _ _ _ _ _ _ k i j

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

lemma normalize_connection (J : ComplexStructure (Fin n)) {x : Space n}
    (hS : x ⬝ᵥ x ≠ 0) {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0)
    (h p : ℝ) (k i j : Fin n) :
    connectionCoeff J x ((2*A*h/(x ⬝ᵥ x))/(2*A))
      ((1-A)/(x ⬝ᵥ x)-(2*A*h/(x ⬝ᵥ x))/2)
      ((2*A*h/(x ⬝ᵥ x))*(1-A⁻¹)/(x ⬝ᵥ x)+(-2*A*h-2+2*A)/(x ⬝ᵥ x)^2/2)
      ((2*A*h/(x ⬝ᵥ x))*((A*q)⁻¹-A⁻¹)/(2*(x ⬝ᵥ x))+
        (2*A*(q*(h+p)-h-q+1)/(x ⬝ᵥ x)^2)/(2*(A*q))+
        (A*(q-1)/(x ⬝ᵥ x))*((A*q)⁻¹-A⁻¹)/(x ⬝ᵥ x))
      (-(2*A*(q*(h+p)-h-q+1)/(x ⬝ᵥ x)^2)/2-
        2*(A*(q-1)/(x ⬝ᵥ x))*(1-A⁻¹)/(x ⬝ᵥ x))
      ((A*(q-1)/(x ⬝ᵥ x))/A) k i j = normalizedConnectionCoeff J x A q h p k i j := by
  unfold normalizedConnectionCoeff normalAlpha normalBeta normalGamma normalDelta normalEpsilon normalZeta
  congr 1 <;> field_simp <;> ring

lemma differentiableAt_radialSquare (x : Space n) :
    DifferentiableAt ℝ (fun y : Space n => y ⬝ᵥ y) x := by
  unfold dotProduct
  fun_prop

/-- Actual normalized Christoffel producer from first derivatives of the metric
profiles. Here h=(log A)'/2 and p=(log q)'/2 in logarithmic radius. -/
theorem christoffel_normalized (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {A q : Space n → ℝ} {x : Space n} {h p : ℝ}
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ i j, g.coeff y i j =
      rawPolarEntry J A (fun z => (1-A z)/(z ⬝ᵥ z))
        (fun z => A z*(q z-1)/(z ⬝ᵥ z)) y i j)
    (hS : x ⬝ᵥ x ≠ 0) (hA0 : A x ≠ 0) (hq0 : q x ≠ 0)
    (hA : DifferentiableAt ℝ A x) (hq : DifferentiableAt ℝ q x)
    (hAd : ∀ i, coordDeriv i A x = (2*A x*h/(x ⬝ᵥ x))*x i)
    (hqd : ∀ i, coordDeriv i q x = (2*q x*p/(x ⬝ᵥ x))*x i)
    (k i j : Fin n) :
    christoffel g x k i j = normalizedConnectionCoeff J x (A x) (q x) h p k i j := by
  have hs := differentiableAt_radialSquare x
  have hB : DifferentiableAt ℝ (fun y => (1-A y)/(y ⬝ᵥ y)) x :=
    by fun_prop (disch := assumption)
  have hC : DifferentiableAt ℝ (fun y => A y*(q y-1)/(y ⬝ᵥ y)) x :=
    by fun_prop (disch := assumption)
  have hBd (l : Fin n) : coordDeriv l (fun y => (1-A y)/(y ⬝ᵥ y)) x =
      ((-2*A x*h-2+2*A x)/(x ⬝ᵥ x)^2)*x l := by
    simp (disch := first | assumption | fun_prop) only [coordDeriv_div,
      coordDeriv_sub, coordDeriv_const, coordDeriv_radialSquare, hAd]
    field_simp
    ring
  have hCd (l : Fin n) : coordDeriv l (fun y => A y*(q y-1)/(y ⬝ᵥ y)) x =
      (2*A x*(q x*(h+p)-h-q x+1)/(x ⬝ᵥ x)^2)*x l := by
    simp (disch := first | assumption | fun_prop) only [coordDeriv_div,
      coordDeriv_mul, coordDeriv_sub, coordDeriv_const, coordDeriv_radialSquare, hAd, hqd]
    field_simp
    ring
  have hcval : A x*(q x-1)/(x ⬝ᵥ x) = (A x*q x-A x)/(x ⬝ᵥ x) := by ring
  rw [christoffel_of_rawPolar g J hmetric hS hA0 (mul_ne_zero hA0 hq0) rfl hcval
    hA hB hC hAd hBd hCd]
  exact normalize_connection J hS hA0 hq0 h p k i j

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

lemma gradient_normalAlpha {u : Space n → ℝ} {x : Space n} {ud : ℝ}
    (hS : x ⬝ᵥ x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hdu : ∀ i, coordDeriv i u x = (ud)/(x ⬝ᵥ x)*x i)
    (i : Fin n) :
    coordDeriv i (fun y => normalAlpha (y ⬝ᵥ y) (u y)) x =
      normalAlphaD (x ⬝ᵥ x) (u x) ud*x i := by
  have hs := differentiableAt_radialSquare x
  simp only [normalAlpha, normalAlphaD]
  simp (disch := first | assumption | exact pow_ne_zero _ hS | fun_prop) only
    [coordDeriv_div, coordDeriv_radialSquare, hdu]
  field_simp

lemma gradient_normalBeta {A u : Space n → ℝ} {x : Space n} {ud : ℝ}
    (hS : x ⬝ᵥ x ≠ 0)
    (hA : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x)
    (hdA : ∀ i, coordDeriv i A x = (2*A x*u x)/(x ⬝ᵥ x)*x i)
    (hdu : ∀ i, coordDeriv i u x = (ud)/(x ⬝ᵥ x)*x i)
    (i : Fin n) :
    coordDeriv i (fun y => normalBeta (y ⬝ᵥ y) (A y) (u y)) x =
      normalBetaD (x ⬝ᵥ x) (A x) (u x) ud*x i := by
  have hs := differentiableAt_radialSquare x
  simp only [normalBeta, normalBetaD]
  simp (disch := first | assumption | exact pow_ne_zero _ hS | fun_prop) only
    [coordDeriv_div, coordDeriv_add, coordDeriv_sub, coordDeriv_mul, coordDeriv_const, coordDeriv_radialSquare, hdA, hdu]
  field_simp
  ring

lemma gradient_normalGamma {A u : Space n → ℝ} {x : Space n} {ud : ℝ}
    (hS : x ⬝ᵥ x ≠ 0)
    (hA : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x)
    (hdA : ∀ i, coordDeriv i A x = (2*A x*u x)/(x ⬝ᵥ x)*x i)
    (hdu : ∀ i, coordDeriv i u x = (ud)/(x ⬝ᵥ x)*x i)
    (i : Fin n) :
    coordDeriv i (fun y => normalGamma (y ⬝ᵥ y) (A y) (u y)) x =
      normalGammaD (x ⬝ᵥ x) (A x) (u x) ud*x i := by
  have hs := differentiableAt_radialSquare x
  simp only [normalGamma, normalGammaD]
  simp (disch := first | assumption | exact pow_ne_zero _ hS | fun_prop) only
    [coordDeriv_div, coordDeriv_pow, coordDeriv_add, coordDeriv_sub, coordDeriv_mul, coordDeriv_const, coordDeriv_radialSquare, hdA, hdu]
  field_simp
  ring

lemma gradient_normalDelta {q v : Space n → ℝ} {x : Space n} {vd : ℝ}
    (hS : x ⬝ᵥ x ≠ 0)
    (hq : DifferentiableAt ℝ q x)
    (hv : DifferentiableAt ℝ v x)
    (hdq : ∀ i, coordDeriv i q x = (2*q x*v x)/(x ⬝ᵥ x)*x i)
    (hdv : ∀ i, coordDeriv i v x = (vd)/(x ⬝ᵥ x)*x i)
    (i : Fin n) :
    coordDeriv i (fun y => normalDelta (y ⬝ᵥ y) (q y) (v y)) x =
      normalDeltaD (x ⬝ᵥ x) (q x) (v x) vd*x i := by
  have hs := differentiableAt_radialSquare x
  simp only [normalDelta, normalDeltaD]
  simp (disch := first | assumption | exact pow_ne_zero _ hS | fun_prop) only
    [coordDeriv_div, coordDeriv_pow, coordDeriv_add, coordDeriv_sub, coordDeriv_const, coordDeriv_radialSquare, hdq, hdv]
  field_simp
  ring

lemma gradient_normalEpsilon {A q u v : Space n → ℝ} {x : Space n} {ud vd : ℝ}
    (hS : x ⬝ᵥ x ≠ 0)
    (hA : DifferentiableAt ℝ A x)
    (hq : DifferentiableAt ℝ q x)
    (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x)
    (hdA : ∀ i, coordDeriv i A x = (2*A x*u x)/(x ⬝ᵥ x)*x i)
    (hdq : ∀ i, coordDeriv i q x = (2*q x*v x)/(x ⬝ᵥ x)*x i)
    (hdu : ∀ i, coordDeriv i u x = (ud)/(x ⬝ᵥ x)*x i)
    (hdv : ∀ i, coordDeriv i v x = (vd)/(x ⬝ᵥ x)*x i)
    (i : Fin n) :
    coordDeriv i (fun y => normalEpsilon (y ⬝ᵥ y) (A y) (q y) (u y) (v y)) x =
      normalEpsilonD (x ⬝ᵥ x) (A x) (q x) (u x) (v x) ud vd*x i := by
  have hs := differentiableAt_radialSquare x
  simp only [normalEpsilon, normalEpsilonD]
  simp (disch := first | assumption | exact pow_ne_zero _ hS | fun_prop) only
    [coordDeriv_div, coordDeriv_pow, coordDeriv_add, coordDeriv_sub, coordDeriv_mul, coordDeriv_const, coordDeriv_radialSquare, hdA, hdq, hdu, hdv]
  field_simp
  ring

lemma gradient_normalZeta {q v : Space n → ℝ} {x : Space n}
    (hS : x ⬝ᵥ x ≠ 0)
    (hq : DifferentiableAt ℝ q x)
    (hdq : ∀ i, coordDeriv i q x = (2*q x*v x)/(x ⬝ᵥ x)*x i)
    (i : Fin n) :
    coordDeriv i (fun y => normalZeta (y ⬝ᵥ y) (q y)) x =
      normalZetaD (x ⬝ᵥ x) (q x) (v x)*x i := by
  have hs := differentiableAt_radialSquare x
  simp only [normalZeta, normalZetaD]
  simp (disch := first | assumption | exact pow_ne_zero _ hS | fun_prop) only
    [coordDeriv_div, coordDeriv_sub, coordDeriv_const, coordDeriv_radialSquare, hdq]
  field_simp
  ring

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

lemma normalTrace_identity (N S A q u v : ℝ) (hS : S ≠ 0) :
    normalAlpha S u*(N+1)+normalBeta S A u+
      (normalGamma S A u+normalDelta S q v)*S+normalZeta S q =
      normalTrace N S u v := by
  unfold normalAlpha normalBeta normalGamma normalDelta normalZeta normalTrace
  field_simp
  ring

lemma normalTraceD_identity (N S A q u v ud vd : ℝ) (hS : S ≠ 0) :
    normalAlphaD S u ud*(N+1)+normalBetaD S A u ud+
      (normalGammaD S A u ud+normalDeltaD S q v vd)*S+
      2*(normalGamma S A u+normalDelta S q v)+normalZetaD S q v =
      normalTraceD N S u v ud vd := by
  unfold normalAlphaD normalBetaD normalGammaD normalDeltaD normalZetaD
    normalGamma normalDelta normalTraceD
  field_simp
  ring

lemma normalized_ricci_zero (N S A q u v ud : ℝ) (hS : S ≠ 0) :
    let a := normalAlpha S u
    let b := normalBeta S A u
    let f := normalZeta S q
    let bd := normalBetaD S A u ud
    let T := normalTrace N S u v
    2*a+N*b+bd*S-2*f-T+T*b*S-2*a*b*S =
      horizontalRicciNumerator N A q u v ud/S := by
  dsimp only
  unfold normalAlpha normalBeta normalZeta normalBetaD normalTrace horizontalRicciNumerator
  field_simp
  ring

lemma normalized_ricci_one (N S A q u v ud vd : ℝ) (hS : S ≠ 0) :
    let a := normalAlpha S u
    let b := normalBeta S A u
    let c := normalGamma S A u
    let d := normalDelta S q v
    let f := normalZeta S q
    let ad := normalAlphaD S u ud
    let cd := normalGammaD S A u ud
    let T := normalTrace N S u v
    let Td := normalTraceD N S u v ud vd
    2*ad+cd*S+(N+2)*c-2*d-Td+T*(2*a+c*S)-
      ((2*a+b+c*S)^2+(a+d*S+f)^2+(N-2)*a^2-2*a*b) =
      (radialRicciNumerator N u v ud vd-horizontalRicciNumerator N A q u v ud)/S^2 := by
  dsimp only
  unfold normalAlpha normalBeta normalGamma normalDelta normalZeta normalAlphaD normalGammaD
    normalTrace normalTraceD radialRicciNumerator horizontalRicciNumerator
  field_simp
  ring

lemma normalized_ricci_two (N S A q u v ud vd : ℝ) (hS : S ≠ 0) :
    let a := normalAlpha S u
    let b := normalBeta S A u
    let d := normalDelta S q v
    let e := normalEpsilon S A q u v
    let f := normalZeta S q
    let ed := normalEpsilonD S A q u v ud vd
    let fd := normalZetaD S q v
    let T := normalTrace N S u v
    2*d+ed*S+(N+2)*e-2*fd+T*(e*S-2*f)-
      (2*(a+d*S+f)*(b+e*S-2*f)-(N-2)*f^2-2*a*b) =
      (verticalRicciNumerator N A q u v ud vd-horizontalRicciNumerator N A q u v ud)/S^2 := by
  dsimp only
  unfold normalAlpha normalBeta normalDelta normalEpsilon normalZeta normalEpsilonD normalZetaD
    normalTrace verticalRicciNumerator horizontalRicciNumerator
  field_simp
  ring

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

/-- Exact Cartesian Ricci coefficients for the Berger metric, in logarithmic
radial variables. All curvature operations use the frozen coordinate formula. -/
theorem ricci_normalized (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {A q u v : Space n → ℝ} {x : Space n} {ud vd : ℝ}
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel g y k i j =
      normalizedConnectionCoeff J y (A y) (q y) (u y) (v y) k i j)
    (hS : x ⬝ᵥ x ≠ 0)
    (hA : DifferentiableAt ℝ A x) (hq : DifferentiableAt ℝ q x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hdA : ∀ i, coordDeriv i A x = (2*A x*u x)/(x ⬝ᵥ x)*x i)
    (hdq : ∀ i, coordDeriv i q x = (2*q x*v x)/(x ⬝ᵥ x)*x i)
    (hdu : ∀ i, coordDeriv i u x = ud/(x ⬝ᵥ x)*x i)
    (hdv : ∀ i, coordDeriv i v x = vd/(x ⬝ᵥ x)*x i)
    (i j : Fin n) :
    ricci g x i j =
      horizontalRicciNumerator n (A x) (q x) (u x) (v x) ud/(x ⬝ᵥ x)*(1:Mat n) i j+
      (radialRicciNumerator n (u x) (v x) ud vd-
        horizontalRicciNumerator n (A x) (q x) (u x) (v x) ud)/(x ⬝ᵥ x)^2*x i*x j+
      (verticalRicciNumerator n (A x) (q x) (u x) (v x) ud vd-
        horizontalRicciNumerator n (A x) (q x) (u x) (v x) ud)/(x ⬝ᵥ x)^2*
          (J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  have hs := differentiableAt_radialSquare x
  have ha : DifferentiableAt ℝ (fun y => normalAlpha (y ⬝ᵥ y) (u y)) x := by
    unfold normalAlpha
    fun_prop (disch := assumption)
  have hb : DifferentiableAt ℝ (fun y => normalBeta (y ⬝ᵥ y) (A y) (u y)) x := by
    unfold normalBeta
    fun_prop (disch := assumption)
  have hc : DifferentiableAt ℝ (fun y => normalGamma (y ⬝ᵥ y) (A y) (u y)) x := by
    unfold normalGamma
    fun_prop (disch := exact pow_ne_zero _ hS)
  have hd : DifferentiableAt ℝ (fun y => normalDelta (y ⬝ᵥ y) (q y) (v y)) x := by
    unfold normalDelta
    fun_prop (disch := exact pow_ne_zero _ hS)
  have he : DifferentiableAt ℝ (fun y => normalEpsilon (y ⬝ᵥ y) (A y) (q y) (u y) (v y)) x := by
    unfold normalEpsilon
    fun_prop (disch := exact pow_ne_zero _ hS)
  have hf : DifferentiableAt ℝ (fun y => normalZeta (y ⬝ᵥ y) (q y)) x := by
    unfold normalZeta
    fun_prop (disch := assumption)
  have h := ricci_of_connectionCoeff g J hΓ ha hb hc hd he hf
    (gradient_normalAlpha hS hu hdu) (gradient_normalBeta hS hA hu hdA hdu)
    (gradient_normalGamma hS hA hu hdA hdu) (gradient_normalDelta hS hq hv hdq hdv)
    (gradient_normalEpsilon hS hA hq hu hv hdA hdq hdu hdv)
    (gradient_normalZeta hS hq hdq) i j
  dsimp only at h
  rw [normalTrace_identity _ _ _ _ _ _ hS, normalTraceD_identity _ _ _ _ _ _ _ _ hS,
    normalized_ricci_zero _ _ _ _ _ _ _ hS,
    normalized_ricci_one _ _ _ _ _ _ _ _ hS,
    normalized_ricci_two _ _ _ _ _ _ _ _ hS] at h
  exact h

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
open Matrix Berger
variable {n : ℕ}

lemma coordDeriv_logRadius {x : Space n} (hx : x ≠ 0) (i : Fin n) :
    coordDeriv i logRadius x = x i/(x ⬝ᵥ x) := by
  have hS : x ⬝ᵥ x ≠ 0 := (squareRadius_pos hx).ne'
  unfold logRadius squareRadius
  rw [coordDeriv_mul (differentiableAt_const _)
    ((differentiableAt_radialSquare x).log hS), coordDeriv_const,
    coordDeriv_chain (differentiableAt_radialSquare x) (Real.hasDerivAt_log hS),
    coordDeriv_radialSquare]
  ring

lemma coordDeriv_logProfile {f : ℝ → ℝ} {d : ℝ} {x : Space n}
    (hx : x ≠ 0) (hf : HasDerivAt f d (logRadius x)) (i : Fin n) :
    coordDeriv i (fun y => f (logRadius y)) x = d/(x ⬝ᵥ x)*x i := by
  rw [coordDeriv_chain ((logRadius_smoothAt hx).differentiableAt (by simp)) hf,
    coordDeriv_logRadius hx]
  ring

lemma tensor_eq_rawPolar (J : ComplexStructure (Fin n)) {x : Space n}
    (hx : x ≠ 0) (A q : Space n → ℝ) (i j : Fin n) :
    tensor (radialUnit x) (hopfUnit J x) (A x) (q x) i j =
      rawPolarEntry J A (fun y => (1-A y)/(y ⬝ᵥ y))
        (fun y => A y*(q y-1)/(y ⬝ᵥ y)) x i j := by
  have hr := (radius_pos hx).ne'
  have hs : x ⬝ᵥ x = radius x^2 := (radius_sq x).symm
  simp only [tensor, radialUnit, hopfUnit, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, rawPolarEntry, hs]
  field_simp

/-- Produces the actual Levi-Civita connection for logarithmic profiles, locally
in a fixed complex label (round gaps can use any label). -/
theorem christoffel_logProfiles (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {A q u v : ℝ → ℝ} {x : Space n} (hx : x ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, g.coeff y =
      tensor (radialUnit y) (hopfUnit J y) (A (logRadius y)) (q (logRadius y)))
    (hA : HasDerivAt A (2*A (logRadius x)*u (logRadius x)) (logRadius x))
    (hq : HasDerivAt q (2*q (logRadius x)*v (logRadius x)) (logRadius x))
    (hA0 : A (logRadius x) ≠ 0) (hq0 : q (logRadius x) ≠ 0)
    (k i j : Fin n) :
    christoffel g x k i j = normalizedConnectionCoeff J x
      (A (logRadius x)) (q (logRadius x)) (u (logRadius x)) (v (logRadius x)) k i j := by
  have hlog := (logRadius_smoothAt hx).differentiableAt (by simp)
  apply christoffel_normalized g J (A := fun y => A (logRadius y))
    (q := fun y => q (logRadius y))
  · filter_upwards [hg, isOpen_ne.mem_nhds hx] with y hy hy0
    intro i j
    rw [hy]
    exact tensor_eq_rawPolar J hy0 (fun z => A (logRadius z)) (fun z => q (logRadius z)) i j
  · exact (squareRadius_pos hx).ne'
  · exact hA0
  · exact hq0
  · exact hA.differentiableAt.comp x hlog
  · exact hq.differentiableAt.comp x hlog
  · exact coordDeriv_logProfile hx hA
  · exact coordDeriv_logProfile hx hq

/-- Full Ricci formula from the Cartesian definition for a locally fixed Berger
label. It includes radial, Hopf and horizontal curvature with mixed terms zero. -/
theorem ricci_logProfiles (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {A q u v : ℝ → ℝ} {x : Space n} {ud vd : ℝ} (hx : x ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, g.coeff y =
      tensor (radialUnit y) (hopfUnit J y) (A (logRadius y)) (q (logRadius y)))
    (hA : ∀ t, HasDerivAt A (2*A t*u t) t)
    (hq : ∀ t, HasDerivAt q (2*q t*v t) t)
    (hA0 : ∀ t, A t ≠ 0) (hq0 : ∀ t, q t ≠ 0)
    (hu : HasDerivAt u ud (logRadius x)) (hv : HasDerivAt v vd (logRadius x))
    (i j : Fin n) :
    let t := logRadius x
    let S := x ⬝ᵥ x
    ricci g x i j =
      horizontalRicciNumerator n (A t) (q t) (u t) (v t) ud/S*(1:Mat n) i j+
      (radialRicciNumerator n (u t) (v t) ud vd-
        horizontalRicciNumerator n (A t) (q t) (u t) (v t) ud)/S^2*x i*x j+
      (verticalRicciNumerator n (A t) (q t) (u t) (v t) ud vd-
        horizontalRicciNumerator n (A t) (q t) (u t) (v t) ud)/S^2*
          (J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j := by
  have hlog := (logRadius_smoothAt hx).differentiableAt (by simp)
  apply ricci_normalized g J (A := fun y => A (logRadius y))
    (q := fun y => q (logRadius y)) (u := fun y => u (logRadius y))
    (v := fun y => v (logRadius y))
  · filter_upwards [hg.eventually_nhds, isOpen_ne.mem_nhds hx] with y hy hy0
    intro k i j
    exact christoffel_logProfiles g J hy0 hy (hA _) (hq _) (hA0 _) (hq0 _) k i j
  · exact (squareRadius_pos hx).ne'
  · exact (hA _).differentiableAt.comp x hlog
  · exact (hq _).differentiableAt.comp x hlog
  · exact hu.differentiableAt.comp x hlog
  · exact hv.differentiableAt.comp x hlog
  · exact coordDeriv_logProfile hx (hA _)
  · exact coordDeriv_logProfile hx (hq _)
  · exact coordDeriv_logProfile hx hu
  · exact coordDeriv_logProfile hx hv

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

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

lemma polar_quadratic (x z w : Space n) (a b c : ℝ) :
    (∑ i, ∑ j, (a*(1:Mat n) i j+b*x i*x j+c*z i*z j)*w i*w j) =
      a*(w ⬝ᵥ w)+b*(x ⬝ᵥ w)^2+c*(z ⬝ᵥ w)^2 := by
  calc
    _ = w ⬝ᵥ ((a • (1:Mat n)+b • vecMulVec x x+c • vecMulVec z z) *ᵥ w) := by
      simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
      rw [dotProduct_comm w x, dotProduct_comm w z]
      ring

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
open Matrix Berger
variable {n : ℕ}

/-- Eigenvalue positivity implies nonnegative Ricci as the frozen bilinear form,
including all directions, not only radial or eigenvector test directions. -/
lemma polarCoefficients_nonnegative (J : ComplexStructure (Fin n))
    {x : Space n} (hx : x ≠ 0) {H R V : ℝ}
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hV : 0 ≤ V) (w : Space n) :
    0 ≤ ∑ i, ∑ j, (H/(x ⬝ᵥ x)*(1:Mat n) i j+
      (R-H)/(x ⬝ᵥ x)^2*x i*x j+
      (V-H)/(x ⬝ᵥ x)^2*(J.matrix *ᵥ x) i*(J.matrix *ᵥ x) j)*w i*w j := by
  rw [polar_quadratic]
  have hb := two_vector_bessel (radialUnit_unit hx) (hopfUnit_unit J hx)
    (radial_hopf_orthogonal J x) w
  have hr := (radius_pos hx).ne'
  have hS : 0 < x ⬝ᵥ x := squareRadius_pos hx
  have hs : x ⬝ᵥ x = radius x^2 := (radius_sq x).symm
  have heq : H/(x ⬝ᵥ x)*(w ⬝ᵥ w)+(R-H)/(x ⬝ᵥ x)^2*(x ⬝ᵥ w)^2+
      (V-H)/(x ⬝ᵥ x)^2*((J.matrix *ᵥ x) ⬝ᵥ w)^2 =
      (H*((w ⬝ᵥ w)-(radialUnit x ⬝ᵥ w)^2-(hopfUnit J x ⬝ᵥ w)^2)+
        R*(radialUnit x ⬝ᵥ w)^2+V*(hopfUnit J x ⬝ᵥ w)^2)/(x ⬝ᵥ x) := by
    simp only [radialUnit, hopfUnit, smul_dotProduct, smul_eq_mul, hs]
    field_simp
    ring
  rw [heq]
  apply div_nonneg _ hS.le
  exact add_nonneg (add_nonneg (mul_nonneg hH (by linarith))
    (mul_nonneg hR (sq_nonneg _))) (mul_nonneg hV (sq_nonneg _))

end HarmonicCounterexample.Cartesian

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Profiles
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Construction.CSnonempty _root_.OAI.HarmonicCounterexample.Construction.indexNontrivial _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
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

lemma profile_hasDerivAt (μ t : ℝ) :
    HasDerivAt (profile μ) (profile μ t * slope μ t) t := by
  convert! ((primitive_hasDerivAt t).const_mul (-μ)).exp using 1
  all_goals try with_reducible_and_instances rfl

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

namespace HarmonicCounterexample.Schedule

theorem dwellSum_formula (n : ℕ) :
    dwellSum n = (n : ℝ) ^ 8 / 8 + (n : ℝ) ^ 7 / 2 + 7 * (n : ℝ) ^ 6 / 12 -
      7 * (n : ℝ) ^ 4 / 24 + (n : ℝ) ^ 2 / 12 :=
  sum_pow_seven n

theorem dwellSum_nonneg (n : ℕ) : 0 ≤ dwellSum n := by
  exact Finset.sum_nonneg fun i _ => by dsimp [dwell] <;> positivity

theorem dwellSum_scaled :
    Tendsto (fun n => dwellSum n / (n : ℝ) ^ 8) atTop (𝓝 (1 / 8 : ℝ)) := by
  have h := ((((tendsto_const_nhds (x := (1 / 8 : ℝ))).add (tendsto_inv_nat.div_const 2)).add
    ((tendsto_inv_nat.pow 2).const_mul (7 / 12))).sub
    ((tendsto_inv_nat.pow 4).const_mul (7 / 24))).add
    ((tendsto_inv_nat.pow 6).div_const 12)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [dwellSum_formula]
  field_simp

theorem dwell_scaled :
    Tendsto (fun n => dwell n / (n : ℝ) ^ 8) atTop (𝓝 0) := by
  have h := ((tendsto_inv_nat.const_add 1).pow 7).mul tendsto_inv_nat
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp [dwell]
  field_simp

theorem pulse_scaled :
    Tendsto (fun n => pulse n / (n : ℝ) ^ 8) atTop (𝓝 0) := by
  have h := ((tendsto_inv_nat.const_add 1).pow 6).mul (tendsto_inv_nat.pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp [pulse]
  field_simp

lemma cancel_scale_limit {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ 8) atTop (𝓝 a)) :
    Tendsto (fun n => f n / time n) atTop (𝓝 (8 * a)) := by
  have h := hf.div time_scaled (by norm_num : (1 / 8 : ℝ) ≠ 0)
  norm_num only [div_div, div_one] at h
  convert h.congr' (show (fun n => (f n / (n : ℝ) ^ 8) /
    (time n / (n : ℝ) ^ 8)) =ᶠ[atTop] (fun n => f n / time n) from ?_) using 1
  · congr 1
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp

theorem dwellSum_time :
    Tendsto (fun n => dwellSum n / time n) atTop (𝓝 (1 : ℝ)) := by
  simpa using cancel_scale_limit dwellSum_scaled

theorem dwell_time :
    Tendsto (fun n => dwell n / time n) atTop (𝓝 (0 : ℝ)) := by
  simpa using cancel_scale_limit dwell_scaled

theorem pulse_time :
    Tendsto (fun n => pulse n / time n) atTop (𝓝 (0 : ℝ)) := by
  simpa using cancel_scale_limit pulse_scaled

theorem duration_time :
    Tendsto (fun n => (time (n+1) - time n) / time n) atTop (𝓝 (0 : ℝ)) := by
  have h := dwell_time.add (pulse_time.const_mul 4)
  convert h using 1
  · ext n
    rw [time_succ]
    ring
  · norm_num

theorem dwellSum_atTop : Tendsto dwellSum atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 8) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 8 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h := Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hpow dwellSum_scaled
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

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

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

lemma window_one {j : ℕ} {t : ℝ}
    (hlo : time j + 2*pulse j ≤ t)
    (hhi : t ≤ time j + 2*pulse j + dwell j) : window j t = 1 := by
  have hp := pulse_pos j
  rw [window, ramp_one, ramp_zero, sub_zero]
  · apply (div_le_iff₀ hp).2
    linarith
  · apply (le_div_iff₀ hp).2
    linarith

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

namespace HarmonicCounterexample.GlobalGrowth

/-- The full real-time bridge in the proof of the main theorem. A bounded
Riccati matrix controls each period, and sublinear period lengths prevent
hidden growth between endpoints. -/
theorem all_time_log_bound {τ : ℕ → ℝ} {w : ℝ → ℝ} {d α C : ℝ}
    (hτ : Tendsto τ atTop atTop) (hpos : ∀ j, 0 < τ j)
    (hend : Tendsto (fun j => w (τ j) / τ j) atTop (𝓝 d))
    (hduration : Tendsto (fun j => (τ (j+1) - τ j) / τ j) atTop (𝓝 0))
    (hlocal : ∀ᶠ j in atTop, ∀ t ∈ Set.Icc (τ j) (τ (j+1)),
      w t ≤ w (τ j) + C * (τ (j+1) - τ j))
    (hd : 0 ≤ d) (hα : d < α) :
    ∀ᶠ t in atTop, w t ≤ α * t := by
  have hlim := hend.add (hduration.const_mul C)
  simp only [mul_zero, add_zero] at hlim
  have hevent := hlim.eventually (eventually_lt_nhds hα)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hevent.and hlocal)
  filter_upwards [eventually_ge_atTop (τ N)] with t ht
  obtain ⟨j, hjN, hjt, htj⟩ := grid_bracket hτ N ht
  have hj := hN j hjN
  have hdiv : (w (τ j) + C * (τ (j+1) - τ j)) / τ j < α := by
    simpa only [add_div, mul_div_assoc] using hj.1
  calc
    w t ≤ w (τ j) + C * (τ (j+1) - τ j) := hj.2 t ⟨hjt, htj⟩
    _ ≤ α * τ j := ((div_lt_iff₀ (hpos j)).1 hdiv).le
    _ ≤ α * t := mul_le_mul_of_nonneg_left hjt (hd.trans hα.le)

/-- Passing from logarithmic time to radius is an actual bound on every
sufficiently large radius, not just on the discrete schedule. -/
theorem radial_power_bound {y : ℝ → ℝ} {α : ℝ}
    (hy : ∀ t, 0 ≤ y t)
    (hlog : ∀ᶠ t in atTop, Real.log (y t) ≤ α * t) :
    ∀ᶠ r in atTop, y (Real.log r) ≤ r ^ α := by
  have h := Real.tendsto_log_atTop.eventually hlog
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
  by_cases hz : y (Real.log r) = 0
  · rw [hz]
    exact Real.rpow_nonneg hrpos.le _
  · have hypos : 0 < y (Real.log r) := lt_of_le_of_ne (hy _) (Ne.symm hz)
    calc
      y (Real.log r) = Real.exp (Real.log (y (Real.log r))) :=
        (Real.exp_log hypos).symm
      _ ≤ Real.exp (α * Real.log r) := Real.exp_le_exp.2 hr
      _ = r ^ α := by rw [Real.rpow_def_of_pos hrpos, mul_comm]

end HarmonicCounterexample.GlobalGrowth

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
open Schedule GlobalGrowth

lemma profile_dwell {z : ℕ → ℝ → ℝ}
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j + 2*pulse j ≤ t)
    (hhi : t ≤ time j + 2*pulse j + dwell j) :
    profile z qstar j0 t = qstar := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  rw [profile_period hz0 hz1 hj (by linarith) (by rw [time_succ]; linarith),
    increment, hz1 j _ ((le_div_iff₀ hp).2 (by linarith)), window_one hlo hhi]
  ring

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

namespace HarmonicCounterexample
open Matrix
variable {n : ℕ}

lemma christoffel_eq_zero_of_locallyConstant (g : SmoothMetric n) {x : Space n} {M : Mat n}
    (hg : ∀ᶠ y in 𝓝 x, g.coeff y = M) (k i j : Fin n) :
    christoffel g x k i j = 0 := by
  have hd (l i j : Fin n) : coordDeriv l (fun y => g.coeff y i j) x = 0 := by
    rw [coordDeriv_congr (hf := hg.mono fun y hy => congrFun (congrFun hy i) j) l]
    exact coordDeriv_const _ _ _
  simp only [christoffel, hd, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]

lemma ricci_eq_zero_of_locallyConstant (g : SmoothMetric n) {x : Space n} {M : Mat n}
    (hg : ∀ᶠ y in 𝓝 x, g.coeff y = M) (i j : Fin n) : ricci g x i j = 0 := by
  have hΓ : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel g y k i j = 0 :=
    hg.eventually_nhds.mono fun y hy k i j => christoffel_eq_zero_of_locallyConstant g hy k i j
  have hd (l k i j : Fin n) : coordDeriv l (fun y => christoffel g y k i j) x = 0 := by
    rw [coordDeriv_congr (hf := hΓ.mono fun y hy => hy k i j) l]
    exact coordDeriv_const _ _ _
  simp only [ricci, hd, hΓ.self_of_nhds, sub_self, Finset.sum_const_zero, mul_zero, add_zero]

end HarmonicCounterexample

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

namespace HarmonicCounterexample.Cartesian
open Matrix Berger
variable {n : ℕ}

lemma rawCoefficient_locally_fixed (c q : ℝ → ℝ) (J : ℝ → ComplexStructure (Fin n))
    (hJ : ∀ t, (∀ᶠ s in 𝓝 t, J s = J t) ∨ (∀ᶠ s in 𝓝 t, q s = 1))
    {x : Space n} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, rawCoefficient c q J y = tensor (radialUnit y)
      (hopfUnit (J (logRadius x)) y) (c (logRadius y)) (q (logRadius y)) := by
  have hne : ∀ᶠ y : Space n in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  rcases hJ (logRadius x) with hconst | hround
  · have h := (logRadius_smoothAt hx).continuousAt.eventually hconst
    filter_upwards [hne, h] with y hy hJy
    simp only [rawCoefficient, ite_eq_right hy, hJy]
  · have h := (logRadius_smoothAt hx).continuousAt.eventually hround
    filter_upwards [hne, h] with y hy hqy
    simp [rawCoefficient, hy, hqy, tensor]

/-- Genuine global Ricci positivity of the constructed smooth metric from the
three exact scalar eigenvalue inequalities. The origin and all switching gaps
are included; no differentiability of the label function is required. -/
theorem bergerMetric_ricciNonnegative (c q u v : ℝ → ℝ)
    (J : ℝ → ComplexStructure (Fin n))
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (hcp : ∀ t, 0 < c t) (hqp : ∀ t, 0 < q t)
    (hJ : ∀ t, (∀ᶠ s in 𝓝 t, J s = J t) ∨ (∀ᶠ s in 𝓝 t, q s = 1))
    {T : ℝ} (hc0 : ∀ t ≤ T, c t = 1) (hq0 : ∀ t ≤ T, q t = 1)
    (hdc : ∀ t, HasDerivAt c (2*c t*u t) t)
    (hdq : ∀ t, HasDerivAt q (2*q t*v t) t)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hR : ∀ t, 0 ≤ radialRicciNumerator n (u t) (v t) (deriv u t) (deriv v t))
    (hH : ∀ t, 0 ≤ horizontalRicciNumerator n (c t) (q t) (u t) (v t) (deriv u t))
    (hV : ∀ t, 0 ≤ verticalRicciNumerator n (c t) (q t) (u t) (v t) (deriv u t) (deriv v t)) :
    RicciNonnegative (bergerMetric c q J hc hq hcp hqp hJ hc0 hq0) := by
  let g := bergerMetric c q J hc hq hcp hqp hJ hc0 hq0
  intro x w
  by_cases hx : x = 0
  · subst x
    have he : ∀ᶠ y : Space n in 𝓝 0, radius y < Real.exp T :=
      (radius_continuous.tendsto 0).eventually (eventually_lt_nhds (by simpa using Real.exp_pos T))
    have hflat : ∀ᶠ y : Space n in 𝓝 0, g.coeff y = 1 :=
      he.mono fun y hy => rawCoefficient_euclidean c q J hc0 hq0 hy
    have hzero := ricci_eq_zero_of_locallyConstant g hflat
    change 0 ≤ ∑ i, ∑ j, ricci g 0 i j*w i*w j
    simp only [hzero, zero_mul, Finset.sum_const_zero, le_refl]
  · have hr (i j : Fin n) := ricci_logProfiles g (J (logRadius x)) hx
      (rawCoefficient_locally_fixed c q J hJ hx) hdc hdq
      (fun t => (hcp t).ne') (fun t => (hqp t).ne')
      (hu (logRadius x)).hasDerivAt (hv (logRadius x)).hasDerivAt i j
    change 0 ≤ ∑ i, ∑ j, ricci g x i j*w i*w j
    simp only [hr]
    exact polarCoefficients_nonnegative (J (logRadius x)) hx (hH _) (hR _) (hV _) w

end HarmonicCounterexample.Cartesian

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_AngularStream
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]

attribute [local instance] OAI.HarmonicCounterexample.AngularStream.instNormedAddCommGroupContinuousLinearMapRealId_solutions
attribute [local instance] OAI.HarmonicCounterexample.AngularStream.instNormedSpaceRealContinuousLinearMapId_solutions
lemma angular_symmetric (r B : ℝ) (D0 : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (s : ℕ → Fin n → ℝ) {qstar : ℝ} (hq : 1 ≤ qstar) (j0 : ℕ)
    (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))
    (hD : ∀ d x y,inner ℝ (direction D0 D d x) y=inner ℝ x (direction D0 D d y))
    (t : ℝ) (x y : E) :
    inner ℝ (angular r (B • (1:E →L[ℝ] E)) D0 D s qstar j0 t x) y=
      inner ℝ x (angular r (B • (1:E →L[ℝ] E)) D0 D s qstar j0 t y) := by
  obtain ⟨d,q,_,he⟩ := angular_representation r (B • (1:E →L[ℝ] E)) D0 D s hq j0 hpos t
  rw [he]
  simp only [PulseTaylor.angular,add_apply,smul_apply,
    one_apply_eq_self,inner_add_left,inner_add_right,real_inner_smul_left,
    inner_smul_right,hD d x y]

end HarmonicCounterexample.AngularStream

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseSystem
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped Matrix.Norms.Frobenius BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions
local instance instNormedSpaceRealContinuousLinearMapIdForallMatrix_solutions_r822278_1 : NormedSpace ℝ ((ι → ℝ) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- Exact normalization of a positive scalar diagonal leg, with a bound
independent of its length and anisotropy. -/
theorem diagonal_leg_normalizer (u v : ι → ℝ) {θ : ℝ}
    (hu : ∀ i,1 ≤ u i) (hv : ∀ i,0 ≤ v i) (hθ : 0 < θ) :
    ∃ D : (Matrix ι ι ℝ)ˣ,
      (D:Matrix ι ι ℝ)=Matrix.diagonal u+θ • Matrix.diagonal v ∧
      (∀ i,0 < (D:Matrix ι ι ℝ) i i) ∧
      ‖(↑D⁻¹:Matrix ι ι ℝ)*Matrix.diagonal v‖ ≤ ‖diagonalL (ι:=ι)‖*θ⁻¹ := by
  classical
  let d := fun i => u i+θ*v i
  have hd (i : ι) : 0 < d i := by
    have := hu i
    have := mul_nonneg hθ.le (hv i)
    dsimp [d]
    linarith
  let D : (Matrix ι ι ℝ)ˣ :=
    { val := Matrix.diagonal d
      inv := Matrix.diagonal (fun i => (d i)⁻¹)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        simp only [mul_inv_cancel₀ (hd _).ne']
        exact Matrix.diagonal_one
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        simp only [inv_mul_cancel₀ (hd _).ne']
        exact Matrix.diagonal_one }
  refine ⟨D,?_,?_,?_⟩
  · change Matrix.diagonal d=_
    simp only [d,← Matrix.diagonal_smul,← Matrix.diagonal_add]
    rfl
  · intro i
    simpa only [D,Units.val_mk,Matrix.diagonal_apply_eq] using hd i
  · let k := fun i => v i/d i
    have hkn : ∀ i,|k i| ≤ θ⁻¹ := by
      intro i
      have hk0 : 0 ≤ k i := div_nonneg (hv i) (hd i).le
      rw [abs_of_nonneg hk0]
      apply (div_le_iff₀ (hd i)).2
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hθ).2
      dsimp [d]
      have := hu i
      nlinarith
    have hk : ‖k‖ ≤ θ⁻¹ := (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hθ.le)).2 hkn
    have he : (↑D⁻¹:Matrix ι ι ℝ)*Matrix.diagonal v=diagonalL k := by
      change Matrix.diagonal (fun i => (d i)⁻¹)*Matrix.diagonal v=Matrix.diagonal k
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      change (d i)⁻¹*v i=v i/d i
      rw [div_eq_mul_inv,mul_comm]
    rw [he]
    exact ((diagonalL (ι:=ι)).le_opNorm k).trans
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _))

/-- The normalizer belongs to the ACTUAL scalar propagation columns, not
freely chosen diagonal data. -/
theorem actual_diagonal_normalizer {A : ι → ℝ → ℝ} {p : ℝ → ℝ}
    (hA : ∀ i,Continuous (A i)) (hp : Continuous p)
    (MA : ι → ℝ) {Mp t θ : ℝ} (hMA : ∀ i,0 ≤ MA i) (hMp : 0 ≤ Mp)
    (hAn : ∀ i s,|A i s| ≤ MA i) (hpn : ∀ s,|p s| ≤ Mp)
    (hAp : ∀ i s,0 ≤ s → 0 ≤ A i s) (ht : 0 ≤ t) (hθ : 0 < θ) :
    ∃ D : (Matrix ι ι ℝ)ˣ,
      (D:Matrix ι ι ℝ)=Matrix.diagonal (fun i => scalarU (A i) p t)+
        θ • Matrix.diagonal (fun i => scalarV (A i) p t) ∧
      (∀ i,0 < (D:Matrix ι ι ℝ) i i) ∧
      ‖(↑D⁻¹:Matrix ι ι ℝ)*Matrix.diagonal (fun i => scalarV (A i) p t)‖ ≤
        ‖diagonalL (ι:=ι)‖*θ⁻¹ := by
  apply diagonal_leg_normalizer _ _ (fun i => ?_) (fun i => ?_) hθ
  · exact (actual_scalar_leg_nonnegative (hA i) hp (hMA i) hMp (hAn i) hpn (hAp i) ht).1
  · exact (actual_scalar_leg_nonnegative (hA i) hp (hMA i) hMp (hAn i) hpn (hAp i) ht).2

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_GlobalControl
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

lemma weighted_slope_gap_deriv {A S : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {C t : ℝ} (hS : (S t).IsSymmetric)
    (hD : HasDerivAt S (A t-b t • S t-S t*S t) t) (v : E) :
    HasDerivAt (fun s => integratingWeight (fun s => 2*C+b s) s * ⟪v,C • v-S s v⟫_ℝ)
      (integratingWeight (fun s => 2*C+b s) t *
        (‖C • v-S t v‖^2+(C^2+b t*C)*‖v‖^2-⟪v,A t v⟫_ℝ)) t := by
  have hv : HasDerivAt (fun s => C • v-S s v)
      (-(A t v-b t • S t v-S t (S t v))) t := by
    simpa only [map_zero,add_zero,sub_apply,smul_apply,mul_apply_eq_comp,zero_sub] using
      (hasDerivAt_const t (C • v)).fun_sub (hD.clm_apply (hasDerivAt_const t v))
  have hd := (integratingWeight_deriv (b := fun s => 2*C+b s) (continuous_const.add hb) t).fun_mul
    ((hasDerivAt_const t v).inner ℝ hv)
  have hs : ⟪v,S t (S t v)⟫_ℝ = ‖S t v‖^2 := by
    calc
      ⟪v,S t (S t v)⟫_ℝ = ⟪S t v,S t v⟫_ℝ := (hS v (S t v)).symm
      _ = ‖S t v‖^2 := real_inner_self_eq_norm_sq _
  have hn : ‖C • v-S t v‖^2 = C^2*‖v‖^2-2*C*⟪v,S t v⟫_ℝ+‖S t v‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left]
    ring
  convert hd using 1 <;> first | rfl |
    (simp only [inner_zero_left,inner_neg_right,inner_sub_right,
      inner_smul_right,real_inner_self_eq_norm_sq,hs,hn] <;> ring)

lemma riccati_quadratic_upper {A S : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {C l MA Mb : ℝ} (hC : 0 ≤ C) (hlC : l ≤ C)
    (hbnd : ∀ t, |b t| ≤ Mb) (hCbound : MA ≤ C^2-Mb*C)
    (hAbnd : ∀ t v, ⟪v,A t v⟫_ℝ ≤ MA*‖v‖^2)
    (hS : ∀ t, 0 ≤ t → (S t).IsSymmetric)
    (hD : ∀ t, 0 ≤ t → HasDerivAt S (A t-b t • S t-S t*S t) t)
    (hi : S 0 = l • (1 : E →L[ℝ] E)) {t : ℝ} (ht : 0 ≤ t) (v : E) :
    ⟪v,S t v⟫_ℝ ≤ C*‖v‖^2 := by
  let F (s : ℝ) := integratingWeight (fun s => 2*C+b s) s * ⟪v,C • v-S s v⟫_ℝ
  have hnonneg (s : ℝ) : 0 ≤ ‖C • v-S s v‖^2+(C^2+b s*C)*‖v‖^2-⟪v,A s v⟫_ℝ := by
    have hb0 : -Mb ≤ b s := (abs_le.1 (hbnd s)).1
    have hcoef : MA ≤ C^2+b s*C := by
      nlinarith [mul_le_mul_of_nonneg_right hb0 hC]
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
    have := hAbnd s v
    nlinarith [sq_nonneg ‖C • v-S s v‖]
  have hmono : MonotoneOn F (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro s hs
      exact (weighted_slope_gap_deriv hb (hS s hs) (hD s hs) v).continuousAt.continuousWithinAt
    · intro s hs
      exact (weighted_slope_gap_deriv hb (hS s (interior_subset hs))
        (hD s (interior_subset hs)) v).hasDerivWithinAt
    · intro s _
      exact mul_nonneg (integratingWeight_pos _ _).le (hnonneg s)
  have hzero : 0 ≤ F 0 := by
    simp only [F,hi,integratingWeight_initial,one_mul,smul_apply,one_apply_eq_self,
      inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]
  have hpos : 0 ≤ F t := hzero.trans (hmono (by simp : (0:ℝ) ∈ Set.Ici (0:ℝ)) ht ht)
  have hiq : 0 ≤ ⟪v,C • v-S t v⟫_ℝ :=
    (mul_nonneg_iff_of_pos_left (integratingWeight_pos _ _)).1 hpos
  simpa only [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,sub_nonneg] using hiq

lemma symmetric_norm_bound {S : E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (hs : S.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪v,S v⟫_ℝ)
    (hb : ∀ v, ⟪v,S v⟫_ℝ ≤ C*‖v‖^2) : ‖S‖ ≤ C := by
  rw [S.norm_eq_iSup_rayleighQuotient hs]
  apply ciSup_le
  intro v
  by_cases hv : v = 0
  · simp [hv,hC]
  · have hn : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    have hp := hpos v
    have hupper := hb v
    change |⟪S v,v⟫_ℝ / ‖v‖^2| ≤ C
    rw [real_inner_comm v (S v),abs_of_nonneg (div_nonneg hp hn.le)]
    exact (div_le_iff₀ hn).2 hupper

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The history-independent Riccati bound is proved for the actual center-regular
PB solution. It is not an assumption on an arbitrary incoming solution. -/
theorem actual_slope_norm_bound {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAs : ∀ t x y,inner ℝ (A t x) y=inner ℝ x (A t y))
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {t : ℝ} (ht : 0 ≤ t) :
    ‖slope A p l t‖ ≤ l+MA+Mp+1 := by
  let C := l+MA+Mp+1
  have hC : 0 ≤ C := by dsimp [C] <;> linarith
  have hCbound : MA ≤ C^2-Mp*C := by
    have hc1 : 1 ≤ C-Mp := by dsimp [C] <;> linarith
    have hc2 : MA ≤ C := by dsimp [C] <;> linarith
    have hm := mul_le_mul_of_nonneg_left hc1 hC
    nlinarith
  have hu (s : ℝ) := actual_value_unit_all_time hA hp hMA hMp hAn hpn hAp hl hAc hpc s
  have hsym (s : ℝ) : (slope A p l s).IsSymmetric :=
    slope_symmetric hA hp hMA hMp hAn hpn hAs l s (hu s)
  apply symmetric_norm_bound hC (hsym t)
  · exact slope_nonnegative hA hp hMA hMp hAn hpn hAp hl ht (hu t)
  · apply riccati_quadratic_upper hp hC (show l ≤ C by dsimp [C] <;> linarith)
      hpn hCbound
    · intro s x
      calc
        inner ℝ x (A s x) ≤ ‖x‖*‖A s x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖*(MA*‖x‖) := mul_le_mul_of_nonneg_left
          (((A s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hAn s) (norm_nonneg x)))
          (norm_nonneg x)
        _ = MA*‖x‖^2 := by ring
    · intro s _;exact hsym s
    · intro s _;exact slope_deriv hA hp hMA hMp hAn hpn l s (hu s)
    · exact slope_initial A p l
    · exact ht

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

variable (s : ℕ → Fin n → ℝ) (j0 : ℕ)
  (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))

include hpos

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_35
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_35
omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.coefficient_symmetric (b : ξ) (t : ℝ) (x y : E b) :
    inner ℝ (G.coefficient slot s j0 b t x) y=inner ℝ x (G.coefficient slot s j0 b t y) := by
  simp only [HistoryGeometry.coefficient,smul_apply,real_inner_smul_left,inner_smul_right]
  congr 1
  apply angular_symmetric S.r (S.B b) (G.D₀ b) (fun i => S.D b (slot i)) s G.qstar_ge j0 hpos
  intro d x y;cases d with
  | none => exact G.D₀symm b x y
  | some i => exact G.Dsymm b (slot i) x y

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma zero_stretch (j : ℕ) (t : ℝ) (i : Fin n) :
    packetStretch (0:Fin n → ℝ) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2) := by
  norm_num [packetStretch]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_42
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_42
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_14
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_14_r822278_1 (b : ξ) : NormedSpace ℝ ((E b →L[ℝ] E b) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_15
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_15_r822278_1 (b : ξ) : NormedSpace ℝ (Matrix (ι b) (ι b) ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions_1
local instance instNormedSpaceRealContinuousLinearMapIdForallMatrix_solutions_1_r822278_1 (b : ξ) : NormedSpace ℝ ((ι b → ℝ) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.baseCoefficient_eq (slot : Fin n → κ) (j0 : ℕ) (b : ξ) :
    G.baseCoefficient j0 b=G.coefficient slot 0 j0 b := by
  funext t
  unfold HistoryGeometry.baseCoefficient HistoryGeometry.coefficient angular
  have he : (fun j => activeIncrement S.r (S.B b • (1:E b →L[ℝ] E b))
      (fun i => S.D b (slot i)) 0 j0 j t)=fun _ => (0:E b →L[ℝ] E b) := by
    funext j
    dsimp [activeIncrement]
    split_ifs
    · exact increment_zero S.r _ _ rfl t
    · rfl
  rw [he,tsum_zero,add_zero]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.baseCoefficient_diagonal (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b))
    (j0 : ℕ) (b : ξ) (t : ℝ) :
    orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)=Matrix.diagonal (fun i =>
      G.α t*((base G.qstar j0 t)^S.r*S.B b+
        ((base G.qstar j0 t)^S.r-(base G.qstar j0 t)^(S.r-1))*d₀ b i)) := by
  simp only [HistoryGeometry.baseCoefficient,PulseTaylor.angular,map_smul,map_add,
    orthogonalMatrix_one,hd₀]
  ext i j
  by_cases h : i=j
  · subst j;simp [Matrix.diagonal_apply_eq,smul_eq_mul]
  · simp [h,smul_eq_mul]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.legLambda_properties (slot : Fin n → κ) (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b)) (j0 : ℕ) (b : ξ) :
    ∃ N : ι b → ℝ,(∀ i,0 ≤ N i) ∧
      (∀ i,Continuous (G.legLambda d₀ j0 b i)) ∧
      (∀ i t,|G.legLambda d₀ j0 b i t| ≤ N i) ∧
      (∀ i t,0 ≤ G.legLambda d₀ j0 b i t) := by
  have hp : ∀ j,j0 ≤ j → ∀ t i,packetStretch ((0:ℕ → Fin n → ℝ) j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2) :=
    fun j _ t i => zero_stretch j t i
  have hbc := G.baseCoefficient_eq slot j0 b
  have hc : Continuous (G.baseCoefficient j0 b) := by
    rw [hbc];exact (G.coefficient_smooth slot 0 j0 hp b).continuous
  have he (i : ι b) (t : ℝ) : G.legLambda d₀ j0 b i t=
      matrixEntry i i (orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)) := by
    rw [matrixEntry_apply,G.baseCoefficient_diagonal d₀ hd₀,Matrix.diagonal_apply_eq]
    rfl
  let N : ι b → ℝ := fun i => ‖matrixEntry i i‖*‖orthogonalMatrix (S.basis b)‖*G.bound slot b
  refine ⟨N,fun i => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (G.bound_nonneg slot b),?_,?_,?_⟩
  · intro i
    have hf : G.legLambda d₀ j0 b i=fun t => matrixEntry i i (orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)) := funext (he i)
    rw [hf];exact (matrixEntry i i).continuous.comp ((orthogonalMatrix (S.basis b)).continuous.comp hc)
  · intro i t
    rw [he i t,← Real.norm_eq_abs]
    calc
      _ ≤ ‖matrixEntry i i‖*‖orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)‖ := (matrixEntry i i).le_opNorm _
      _ ≤ ‖matrixEntry i i‖*(‖orthogonalMatrix (S.basis b)‖*‖G.baseCoefficient j0 b t‖) :=
        mul_le_mul_of_nonneg_left ((orthogonalMatrix (S.basis b)).le_opNorm _) (norm_nonneg _)
      _ ≤ N i := by
        dsimp [N];rw [mul_assoc,hbc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (G.coefficient_bound slot 0 j0 hp b t) (norm_nonneg _)) (norm_nonneg _)
  · intro i t
    rw [he i t,matrixEntry_apply,orthogonalMatrix_apply,OrthonormalBasis.repr_apply_apply,hbc]
    exact G.coefficient_nonnegative slot 0 j0 hp b t (S.basis b i)

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b, Nontrivial (ι b)] in
lemma HistoryGeometry.leg_normalizer (slot : Fin n → κ) (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b)) (j0 j : ℕ) (b : ξ) :
    ∃ D : (Matrix (ι b) (ι b) ℝ)ˣ,
      (D:Matrix (ι b) (ι b) ℝ)=G.legU d₀ j0 j b+S.θ b • G.legV d₀ j0 j b ∧
      (∀ i,0 < (D:Matrix (ι b) (ι b) ℝ) i i) ∧
      ‖(↑D⁻¹:Matrix (ι b) (ι b) ℝ)*G.legV d₀ j0 j b‖ ≤
        ‖diagonalL (ι:=ι b)‖*(S.θ b)⁻¹ := by
  obtain ⟨N,hN,hc,hb,hp⟩ := G.legLambda_properties slot d₀ hd₀ j0 b
  apply actual_diagonal_normalizer (fun i => (hc i).comp (continuous_const.add continuous_id))
    (G.driftContinuous.comp (continuous_const.add continuous_id)) N hN G.Mpnonneg
    (fun i t => hb i _) (fun t => G.driftBound _) (fun i t _ => hp i _) ?_ (S.hθ b)
  rw [time_succ];linarith [pulse_pos j,dwell_pos j]

end HarmonicCounterexample.LinearODE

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

lemma scalar_leg (s : ℕ → Fin n → ℝ) {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j+pulse j ≤ t) (hhi : t ≤ time (j+1)) :
    scalar s qstar j0 t=base qstar j0 t := by
  rw [scalar,Pulses.profile_period (fun j _ h => scalarPacket_zero_before (s j) h)
    (fun j _ h => scalarPacket_zero_after (s j) h) hj (by linarith [pulse_pos j]) hhi,
    base,Pulses.profile_period (by simp) (by simp) hj (by linarith [pulse_pos j]) hhi]
  simp only [Pulses.increment,scalarPacket_zero_after (s j) (t:=((t-time j)/pulse j)) ((le_div_iff₀ (pulse_pos j)).2 (by linarith)),mul_zero]

end HarmonicCounterexample.AngularStream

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

lemma weighted_telescoping (f w : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, w j * f j =
      w n * partialSum f n -
        ∑ j ∈ Finset.range n, (w (j+1) - w j) * partialSum f (j+1) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [partialSum, Finset.sum_range_succ]
    ring

/-- A bounded primitive makes every nonnegative monotone weighted mean
asymptotically cancel at the scale of its largest weight. -/
lemma weighted_sum_abs_le (f w : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hpartial : ∀ n, |partialSum f n| ≤ C)
    (hw0 : 0 ≤ w 0) (hw : Monotone w) (n : ℕ) :
    |∑ j ∈ Finset.range n, w j * f j| ≤ 2 * C * w n := by
  have hwn : 0 ≤ w n := hw0.trans (hw (Nat.zero_le n))
  rw [weighted_telescoping]
  calc
    |w n * partialSum f n -
        ∑ j ∈ Finset.range n, (w (j+1) - w j) * partialSum f (j+1)|
      ≤ |w n * partialSum f n| +
        |∑ j ∈ Finset.range n, (w (j+1) - w j) * partialSum f (j+1)| := abs_sub _ _
    _ ≤ w n * C + ∑ j ∈ Finset.range n, (w (j+1) - w j) * C := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hwn]
        exact mul_le_mul_of_nonneg_left (hpartial n) hwn
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hw (Nat.le_succ j)))]
        exact mul_le_mul_of_nonneg_left (hpartial (j+1)) (sub_nonneg.2 (hw (Nat.le_succ j)))
    _ = w n * C + (w n - w 0) * C := by rw [← Finset.sum_mul, Finset.sum_range_sub]
    _ ≤ 2 * C * w n := by nlinarith [mul_nonneg hw0 hC]

lemma partialSum_periodic (f : ℕ → ℝ) {M : ℕ} (hper : Function.Periodic f M)
    (hzero : partialSum f M = 0) : Function.Periodic (partialSum f) M := by
  intro n
  simp only [partialSum, add_comm n M, Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range M, f j = 0 := hzero
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simpa [add_comm] using hper j

/-- Full cycles cancel exactly; only a bounded incomplete cycle remains. -/
lemma bounded_primitive_of_periodic (f : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hper : Function.Periodic f M) (hzero : partialSum f M = 0) :
    ∀ n, |partialSum f n| ≤ ∑ j ∈ Finset.range M, |f j| := by
  intro n
  rw [← (partialSum_periodic f hper hzero).map_mod_nat n]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (Nat.mod_lt n hM).le
  · intro i _ _
    exact abs_nonneg _

lemma weighted_periodic_abs_le (f w : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hper : Function.Periodic f M) (hzero : partialSum f M = 0)
    (hw0 : 0 ≤ w 0) (hw : Monotone w) (n : ℕ) :
    |∑ j ∈ Finset.range n, w j * f j| ≤
      2 * (∑ j ∈ Finset.range M, |f j|) * w n :=
  weighted_sum_abs_le f w (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (bounded_primitive_of_periodic f hM hper hzero) hw0 hw n

/-- The precise asymptotic cancellation required by the cycling argument.
No assumption of equal durations is made. -/
theorem weighted_periodic_limit (f w D : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hper : Function.Periodic f M) (hzero : partialSum f M = 0)
    (hw0 : 0 ≤ w 0) (hw : Monotone w) (hD : ∀ n, 0 < D n)
    (hsmall : Tendsto (fun n => w n / D n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, w j * f j) / D n)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖(∑ j ∈ Finset.range n, w j * f j) / D n‖ ≤
        (2 * (∑ j ∈ Finset.range M, |f j|)) * (w n / D n) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD n), ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (hD n)).2
      (weighted_periodic_abs_le f w hM hper hzero hw0 hw n)
  apply squeeze_zero_norm hbound
  simpa using hsmall.const_mul (2 * (∑ j ∈ Finset.range M, |f j|))

end HarmonicCounterexample.Cycling

end

noncomputable section
open Filter
open scoped BigOperators Topology

namespace HarmonicCounterexample.Cycling
open Schedule
open scoped Asymptotics

lemma pulse_little_dwell : pulse =o[atTop] dwell := by
  have hz : ∀ n, dwell n = 0 → pulse n = 0 := by
    intro n hn
    have hpos : 0 < dwell n := by dsimp [dwell] <;> positivity
    exact False.elim (hpos.ne' hn)
  apply (Asymptotics.isLittleO_iff_tendsto hz).2
  have h := Schedule.tendsto_inv_nat.comp (Filter.tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards [] with n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp [pulse, dwell]
  push_cast
  field_simp

lemma dwellSum_big_time : dwellSum =O[atTop] time := by
  apply Asymptotics.isBigO_of_le
  intro n
  rw [Real.norm_of_nonneg (dwellSum_nonneg n), Real.norm_of_nonneg (time_pos n).le]
  change (∑ i ∈ Finset.range n, dwell i) ≤
    10 + ∑ i ∈ Finset.range n, (dwell i + 4 * pulse i)
  rw [Finset.sum_add_distrib]
  have hp : 0 ≤ ∑ i ∈ Finset.range n, 4 * pulse i :=
    Finset.sum_nonneg fun i _ => by dsimp [pulse] <;> positivity
  linarith

lemma small_weighted_error {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    (fun n => e n * dwell n) =o[atTop] dwell := by
  apply (Asymptotics.isLittleO_iff_tendsto (fun n hn => by simp [hn])).2
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  ext n
  have hn : dwell n ≠ 0 := by dsimp [dwell] <;> positivity
  exact mul_div_cancel_right₀ _ hn

lemma small_sum_time {f : ℕ → ℝ} (hf : f =o[atTop] dwell) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, f j) / time n)
      atTop (𝓝 0) := by
  have hd : (0 : ℕ → ℝ) ≤ dwell := fun n => by dsimp [dwell] <;> positivity
  exact ((hf.sum_range hd dwellSum_atTop).trans_isBigO dwellSum_big_time).tendsto_div_nhds_zero

/-- The full endpoint growth calculation: unequal j^7 dwell lengths, O(j^6)
scalar factors, and uniformly vanishing exponent errors are all retained. -/
theorem endpoint_rate {M : ℕ} (hM : 0 < M) (d scalarError exponentError : ℕ → ℝ)
    (hper : Function.Periodic d M) (average : ℝ)
    (haverage : (∑ j ∈ Finset.range M, d j) = (M : ℝ) * average)
    {C : ℝ} (hscalar : ∀ᶠ j in atTop, |scalarError j| ≤ C * pulse j)
    (hexponent : Tendsto exponentError atTop (𝓝 0)) :
    Tendsto (fun n => (∑ j ∈ Finset.range n,
      (scalarError j + dwell j * (d j + exponentError j))) / time n)
      atTop (𝓝 average) := by
  have hcper : Function.Periodic (fun j => d j - average) M := by
    intro j
    change d (j + M) - average = d j - average
    rw [hper j]
  have hzero : partialSum (fun j => d j - average) M = 0 := by
    simp only [partialSum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, haverage, sub_self]
  have hw : Monotone dwell := by
    intro i j hij
    dsimp [dwell]
    gcongr
  have hcycle := weighted_periodic_limit (fun j => d j - average) dwell time hM
    hcper hzero (by norm_num [dwell]) hw time_pos dwell_time
  have hb : scalarError =O[atTop] pulse := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hscalar] with j hj
    have hp : 0 ≤ pulse j := by dsimp [pulse] <;> positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using hj
  have hscalarSum := small_sum_time (hb.trans_isLittleO pulse_little_dwell)
  have herrorSum := small_sum_time (small_weighted_error hexponent)
  have hmean := dwellSum_time.const_mul average
  have h := ((hscalarSum.add hcycle).add hmean).add herrorSum
  convert h using 1
  · ext n
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      dwellSum, ← Finset.sum_mul]
    have hswap : (∑ j ∈ Finset.range n, exponentError j * dwell j) =
        ∑ j ∈ Finset.range n, dwell j * exponentError j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hswap]
    ring
  · simp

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

omit [Fintype ι] [DecidableEq ι] in
lemma transferOrbit_eq_signed_basis (b : ι → E)
    (π : Equiv.Perm ι) (σ : ι → ℝ) (s : ℕ → ℝ) (d : ℕ → ι → ℝ)
    (T : ℕ → E →L[ℝ] E)
    (hT : ∀ n i,T n (b i)=(s n*σ i*d n i) • b (π i)) (i : ι) :
    ∀ n,transferOrbit T (b i) n=orbitAmplitude π σ s d i n • b ((π^[n]) i) := by
  intro n
  induction n with
  | zero => simp [transferOrbit,orbitAmplitude]
  | succ n ih =>
    rw [transferOrbit,ih,map_smul,hT,smul_smul]
    simp only [orbitAmplitude,Finset.prod_range_succ,Function.iterate_succ_apply']

omit [Fintype ι] [DecidableEq ι] in
lemma orbitAmplitude_abs (π : Equiv.Perm ι) (σ : ι → ℝ) (s : ℕ → ℝ)
    (d : ℕ → ι → ℝ) (hσ : ∀ i,|σ i|=1) (hs : ∀ n,0 < s n)
    (hd : ∀ n i,0<d n i) (i : ι) (n : ℕ) :
    |orbitAmplitude π σ s d i n|=∏ j ∈ Finset.range n,s j*d j ((π^[j]) i) := by
  simp only [orbitAmplitude,Finset.abs_prod,abs_mul,hσ,abs_of_pos (hs _),
    abs_of_pos (hd _ _),mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- The exact source cycle-sum formula for true operator products. This also
proves nonvanishing, so taking the real logarithm introduces no zero case. -/
theorem signed_cycle_log_norm (b : ι → E) (hb : ∀ i,‖b i‖=1)
    (π : Equiv.Perm ι) (σ : ι → ℝ) (s : ℕ → ℝ) (d : ℕ → ι → ℝ)
    (T : ℕ → E →L[ℝ] E)
    (hT : ∀ n i,T n (b i)=(s n*σ i*d n i) • b (π i))
    (hσ : ∀ i,|σ i|=1) (hs : ∀ n,0 < s n) (hd : ∀ n i,0<d n i)
    (i : ι) (n : ℕ) :
    0<‖transferOrbit T (b i) n‖ ∧
      Real.log ‖transferOrbit T (b i) n‖=
        ∑ j ∈ Finset.range n,(Real.log (s j)+Real.log (d j ((π^[j]) i))) := by
  have he : ‖transferOrbit T (b i) n‖=∏ j ∈ Finset.range n,s j*d j ((π^[j]) i) := by
    rw [transferOrbit_eq_signed_basis b π σ s d T hT i n,norm_smul,hb,mul_one,
      Real.norm_eq_abs,orbitAmplitude_abs π σ s d hσ hs hd]
  rw [he]
  refine ⟨Finset.prod_pos (fun j _ => mul_pos (hs j) (hd j _)),?_⟩
  rw [Real.log_prod (fun j _ => (mul_pos (hs j) (hd j _)).ne')]
  apply Finset.sum_congr rfl
  intro j _
  exact Real.log_mul (hs j).ne' (hd j _).ne'

lemma finRotate_iterate_add {M : ℕ} [NeZero M] (i : Fin M) (j : ℕ) :
    (finRotate M)^[j] i=i+(↑j:Fin M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,finRotate_apply]
    simp only [Nat.cast_add,Nat.cast_one]
    exact add_assoc _ _ _

lemma cycle_exponents_periodic {M : ℕ} [NeZero M] (d : Fin M → ℝ) (i : Fin M) :
    Function.Periodic (fun j : ℕ => d ((finRotate M)^[j] i)) M := by
  intro j
  simp [finRotate_iterate_add,Nat.cast_add]

lemma cycle_exponents_sum {M : ℕ} [NeZero M] (d : Fin M → ℝ) (i : Fin M) :
    (∑ j ∈ Finset.range M,d ((finRotate M)^[j] i))=∑ k,d k := by
  simp_rw [finRotate_iterate_add]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self]
  exact Equiv.sum_comp (Equiv.addLeft i) d

lemma signedPermutation_mulVec_single (π : Equiv.Perm ι) (i₀ i : ι) (x : ℝ) :
    signedPermutation π i₀ *ᵥ Pi.single i x=
      Pi.single (π i) ((if i=i₀ then (π.sign:ℝ) else 1)*x) := by
  rw [signedPermutation,← Matrix.mulVec_mulVec,Matrix.diagonal_mulVec_single,
    Matrix.permMatrix_mulVec]
  ext j
  change (Pi.single i ((if i=i₀ then (π.sign:ℝ) else 1)*x) : ι → ℝ) (π.symm j)=
    (Pi.single (π i) ((if i=i₀ then (π.sign:ℝ) else 1)*x) : ι → ℝ) j
  simp only [Pi.single_apply,Equiv.symm_apply_eq]

lemma signedPermutation_abs_sign (π : Equiv.Perm ι) (i₀ i : ι) :
    |if i=i₀ then (π.sign:ℝ) else 1|=1 := by
  split_ifs
  · rcases Int.units_eq_one_or π.sign with h|h <;> simp [h]
  · norm_num

end HarmonicCounterexample.Cycling

end

noncomputable section
open Filter
open scoped BigOperators Topology
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Cycling
open Filter HarmonicCounterexample.Schedule
open scoped Topology BigOperators

lemma finite_varying_error {ι : Type*} [Fintype ι] (e : ℕ → ι → ℝ)
    (he : ∀ i,Tendsto (fun n => e n i) atTop (𝓝 0)) (i : ℕ → ι) :
    Tendsto (fun n => e n (i n)) atTop (𝓝 0) := by
  have hp : Tendsto e atTop (𝓝 (0 : ι → ℝ)) := tendsto_pi_nhds.2 he
  apply squeeze_zero_norm (fun n => norm_le_pi_norm (e n) (i n))
  simpa using hp.norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- True endpoint operators, including the determinant-correcting signs and
all scalar-normalization factors, have the averaged selected exponent. This
is not an endpoint-only definition of polynomial growth. -/
theorem endpoint_operator_rate {M : ℕ} [NeZero M] (b : Fin M → E)
    (hb : ∀ i,‖b i‖=1) (σ : Fin M → ℝ) (s : ℕ → ℝ)
    (d : ℕ → Fin M → ℝ) (T : ℕ → E →L[ℝ] E)
    (hT : ∀ n i,T n (b i)=(s n*σ i*d n i) • b (finRotate M i))
    (hσ : ∀ i,|σ i|=1) (hs : ∀ n,0 < s n) (hd : ∀ n i,0<d n i)
    (d₀ : Fin M → ℝ) (e : ℕ → Fin M → ℝ)
    (hlog : ∀ n i,Real.log (d n i)=dwell n*(d₀ i+e n i))
    (he : ∀ i,Tendsto (fun n => e n i) atTop (𝓝 0))
    {C : ℝ} (hscalar : ∀ᶠ n in atTop,|Real.log (s n)| ≤ C*pulse n)
    (i : Fin M) :
    Tendsto (fun n => Real.log ‖transferOrbit T (b i) n‖ / time n)
      atTop (𝓝 ((∑ k,d₀ k)/(M:ℝ))) := by
  have hav : (∑ j ∈ Finset.range M,d₀ ((finRotate M)^[j] i))=
      (M:ℝ)*((∑ k,d₀ k)/(M:ℝ)) := by
    rw [cycle_exponents_sum]
    have hM : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    field_simp [hM]
  have h := endpoint_rate (Nat.pos_of_ne_zero (NeZero.ne M))
    (fun j => d₀ ((finRotate M)^[j] i)) (fun j => Real.log (s j))
    (fun j => e j ((finRotate M)^[j] i)) (cycle_exponents_periodic d₀ i)
    ((∑ k,d₀ k)/(M:ℝ)) hav hscalar
    (finite_varying_error e he (fun j => (finRotate M)^[j] i))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext n
  rw [(signed_cycle_log_norm b hb (finRotate M) σ s d T hT hσ hs hd i n).2]
  simp only [hlog]

end HarmonicCounterexample.Cycling

end

noncomputable section


namespace HarmonicCounterexample.Cycling
open Module LinearODE
open scoped BigOperators InnerProductSpace
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma fromMatrix_matrix (b:OrthonormalBasis ι ℝ E) (M:Matrix ι ι ℝ) :
    orthogonalMatrix b (fromMatrix b M)=M := by
  change (LinearMap.toMatrix b.toBasis b.toBasis) ((LinearMap.toMatrix b.toBasis b.toBasis).symm M)=M
  exact (LinearMap.toMatrix b.toBasis b.toBasis).apply_symm_apply M

omit [FiniteDimensional ℝ E] in
lemma basis_repr_fun (b:OrthonormalBasis ι ℝ E) (i:ι) :
    (fun j=>b.repr (b i) j)=Pi.single i 1 := by
  ext j
  simp only [b.repr_self,PiLp.single_apply,Pi.single_apply]

lemma weightedCycle_action (b:OrthonormalBasis ι ℝ E) (π:Equiv.Perm ι) (i₀ i:ι)
    (s:ℝ) (d:ι→ℝ) : weightedCycle b π i₀ s d (b i)=
      (s*(if i=i₀ then (π.sign:ℝ) else 1)*d (π i)) • b (π i) := by
  apply b.repr.injective
  apply PiLp.ext
  have h := orthogonalMatrix_mulVec b (weightedCycle b π i₀ s d) (b i)
  rw [weightedCycle,fromMatrix_matrix,basis_repr_fun,Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec,signedPermutation_mulVec_single,Matrix.diagonal_mulVec_single] at h
  simp only [mul_one] at h
  intro j
  have hj := congrFun h j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply] at hj
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul,b.repr_self,PiLp.single_apply]
  simp only [weightedCycle]
  rw [←hj]
  split_ifs <;> ring

lemma weightedCycle_injective (b:OrthonormalBasis ι ℝ E) (π:Equiv.Perm ι) (i₀:ι)
    {s:ℝ} (hs:s≠0) {d:ι→ℝ} (hd:∀i,d i≠0) :
    Function.Injective (weightedCycle b π i₀ s d) := by
  have hm : IsUnit (s • (Matrix.diagonal d*signedPermutation π i₀):Matrix ι ι ℝ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_diagonal,signedPermutation_det,mul_one]
    apply isUnit_iff_ne_zero.mpr
    exact mul_ne_zero (pow_ne_zero _ hs) (Finset.prod_ne_zero_iff.mpr (fun i _=>hd i))
  let M := s • (Matrix.diagonal d*signedPermutation π i₀)
  have hi : fromMatrix b (Ring.inverse M)*fromMatrix b M=1 := by
    apply orthogonalMatrix_injective b
    rw [orthogonalMatrix_mul,fromMatrix_matrix,fromMatrix_matrix,orthogonalMatrix_one]
    exact Ring.inverse_mul_cancel M hm
  intro x y h
  have he := congrArg (fromMatrix b (Ring.inverse M)) h
  change (fromMatrix b (Ring.inverse M)*fromMatrix b M) x=
    (fromMatrix b (Ring.inverse M)*fromMatrix b M) y at he
  simpa only [hi,one_apply_eq_self] using he

omit [FiniteDimensional ℝ E] in
lemma transferOrbit_injective (T:ℕ→E→L[ℝ]E) (hT:∀n,Function.Injective (T n)) (n:ℕ) :
    Function.Injective (fun x=>transferOrbit T x n) := by
  induction n with
  | zero => exact fun _ _ h=>h
  | succ n ih => exact fun _ _ h=>ih (hT n h)

end HarmonicCounterexample.Cycling

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped Topology

variable {n : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Exact identification of the constructed angular stream with the genuine
Berger scalar/operator model for that SAME single global selector. -/
lemma angular_globalSlot (r : ℝ) (b D₀ : E) (D : Fin n → E)
    (d : ℝ → Fin n) (hd : ∀ t i,i ≠ d t → bump i (duration n*t)=0)
    (s : ℕ → Fin n → ℝ) (qstar : ℝ) (j0 : ℕ) (t : ℝ) :
    angular r b D₀ D s qstar j0 t=
      PulseTaylor.angular r b ((globalSlot d j0 t).elim D₀ D) (scalar s qstar j0 t) := by
  cases h : pulseIndex j0 t with
  | some j =>
    obtain ⟨hj,ht⟩ := pulseIndex_spec h
    rw [angular_pulse r b D₀ D s hj ht.1 ht.2,
      nonlinearBergerWord_selected r b D (s j) (pulse j) ((t-time j)/pulse j)
        (d ((t-time j)/pulse j)) (hd _),
      scalar_pulse s hj ht.1 ht.2]
    simp only [globalSlot,h,Option.elim]
  | none =>
    simp only [globalSlot,h,Option.elim]
    by_cases ht : t ≤ time j0
    · rw [angular_initial r b D₀ D s ht,scalar_initial s ht,PulseTaylor.angular]
      simp
    · obtain ⟨j,hj,hlo,hhi⟩ := GlobalGrowth.grid_bracket time_atTop j0 (le_of_not_ge ht)
      have hn := pulseIndex_none_iff.1 h j hj
      have htt : time j+pulse j ≤ t := le_of_lt (lt_of_not_ge (fun hh => hn ⟨hlo,hh⟩))
      rw [angular_leg r b D₀ D s hj htt hhi,scalar_leg s hj htt hhi]
end HarmonicCounterexample.AngularStream

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_HopfSpectrum
attribute [-instance] _root_.OAI.HarmonicCounterexample.Construction.Stream.instNeZeroNatNCSWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Certificate
open scoped BigOperators InnerProductSpace

lemma root_pos (l:ℕ) (i:Index l) : 0 < root l i := by
  have h := Real.sq_sqrt (show 0≤49+lambda l i by linarith [lambda_pos l i])
  have hn := Real.sqrt_nonneg (49+lambda l i)
  unfold root;nlinarith [lambda_pos l i]

end HarmonicCounterexample.Construction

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

lemma horizontalSlope_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqp : ∀ t,0<q t) (μ : ℝ) : ContDiff ℝ ∞ (horizontalSlope μ q) :=
  (contDiff_const.mul Scale.weight_smooth).sub ((logSlope_smooth hq hqp).div_const 15)

lemma logSlope_hasDeriv {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (hqp : ∀ t,0<q t) (t : ℝ) : HasDerivAt q (2*q t*logSlope q t) t := by
  convert! (hq t).hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  unfold logSlope
  field_simp [(hqp t).ne']

lemma horizontalScale_hasDeriv {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (hqp : ∀ t,0<q t) (μ t : ℝ) :
    HasDerivAt (horizontalScale μ q) (2*horizontalScale μ q t*horizontalSlope μ q t) t := by
  have hd := ((Scale.profile_hasDerivAt μ t).pow 2).mul
    (((hq t).hasDerivAt).rpow_const (p:=(-1/15:ℝ)) (Or.inl (hqp t).ne'))
  convert! hd using 1
  all_goals try with_reducible_and_instances rfl
  rw [Real.rpow_sub_one (hqp t).ne']
  unfold horizontalScale horizontalSlope logSlope
  simp only [Pi.pow_apply]
  field_simp
  ring

end HarmonicCounterexample.Construction

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

lemma contract_add (M T U : Mat n) :
    tensorContract M (T+U) = tensorContract M T + tensorContract M U := by
  simp [tensorContract, mul_add, Finset.sum_add_distrib]

lemma contract_smul (M T : Mat n) (a : ℝ) :
    tensorContract M (a • T) = a * tensorContract M T := by
  simp only [tensorContract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma contract_rank (M : Mat n) (u v : Space n) :
    tensorContract M (vecMulVec u v) = u ⬝ᵥ (M *ᵥ v) := by
  simp only [tensorContract, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma contract_identity (M : Mat n) : tensorContract M 1 = M.trace := by
  simp [tensorContract, Matrix.one_apply, Matrix.trace]

lemma symmetric_pairing (M : Mat n) (hM : M.IsSymm) (u v : Space n) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

lemma connection_lower_matrix (J : ComplexStructure (Fin n)) (x : Space n)
    (a b c d e f : ℝ) (k : Fin n) :
    (fun i j => connectionCoeff J x a b c d e f k i j) =
      a • (vecMulVec x (Pi.single k 1) + vecMulVec (Pi.single k 1) x) +
      (b*x k) • (1:Mat n) + (c*x k) • vecMulVec x x +
      (d*(J.matrix *ᵥ x) k) • (vecMulVec x (J.matrix *ᵥ x) + vecMulVec (J.matrix *ᵥ x) x) +
      (e*x k) • vecMulVec (J.matrix *ᵥ x) (J.matrix *ᵥ x) +
      f • (vecMulVec (J.matrix k) (J.matrix *ᵥ x) + vecMulVec (J.matrix *ᵥ x) (J.matrix k)) := by
  ext i j
  simp only [connectionCoeff, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
  simp only [eq_comm]
  ring

lemma contract_connection (J : ComplexStructure (Fin n)) (x : Space n)
    (M : Mat n) (hM : M.IsSymm) (D : ℝ)
    (hx : M *ᵥ x = x) (hw : M *ᵥ (J.matrix *ᵥ x) = D • (J.matrix *ᵥ x))
    (a b c d e f : ℝ) (k : Fin n) :
    tensorContract M (fun i j => connectionCoeff J x a b c d e f k i j) =
      (2*a+b*M.trace+c*(x ⬝ᵥ x)+e*D*(x ⬝ᵥ x)-2*f*D)*x k := by
  rw [connection_lower_matrix]
  simp only [contract_add, contract_smul, contract_rank, contract_identity]
  rw [symmetric_pairing M hM x (Pi.single k 1), hx,
    symmetric_pairing M hM (J.matrix *ᵥ x) (J.matrix k), hw]
  have horth : (J.matrix *ᵥ x) ⬝ᵥ x = 0 := by rw [dotProduct_comm, J.orthogonal_radial]
  simp only [single_dotProduct, one_mul, dotProduct_smul, smul_eq_mul,
    J.orthogonal_radial, horth, J.preserves_dot, mul_zero, add_zero]
  have hj : J.matrix k ⬝ᵥ (J.matrix *ᵥ x) = -x k := by
    exact congrFun (J.square_mulVec x) k
  rw [hj]
  ring

lemma polarTensor_symmetric (J : ComplexStructure (Fin n)) (x : Space n) (A D : ℝ) :
    (polarTensor J x A D).IsSymm := by
  unfold Matrix.IsSymm polarTensor
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_vecMulVec]

lemma polarTensor_trace (J : ComplexStructure (Fin n)) {x : Space n}
    (hS : x ⬝ᵥ x ≠ 0) (A D : ℝ) :
    (polarTensor J x A D).trace = 1+((n:ℝ)-2)*A+D := by
  simp only [polarTensor, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_vecMulVec, J.preserves_dot, smul_eq_mul, Fintype.card_fin]
  field_simp
  ring

lemma polarTensor_radial (J : ComplexStructure (Fin n)) {x : Space n}
    (hS : x ⬝ᵥ x ≠ 0) (A D : ℝ) : polarTensor J x A D *ᵥ x = x := by
  rw [polarTensor_mulVec]
  have horth : (J.matrix *ᵥ x) ⬝ᵥ x = 0 := by rw [dotProduct_comm, J.orthogonal_radial]
  rw [horth]
  simp only [mul_zero, zero_smul, add_zero, div_mul_cancel₀ _ hS]
  module

lemma polarTensor_hopf (J : ComplexStructure (Fin n)) {x : Space n}
    (hS : x ⬝ᵥ x ≠ 0) (A D : ℝ) :
    polarTensor J x A D *ᵥ (J.matrix *ᵥ x) = D • (J.matrix *ᵥ x) := by
  rw [polarTensor_mulVec, J.orthogonal_radial, J.preserves_dot]
  simp only [mul_zero, zero_smul, add_zero, div_mul_cancel₀ _ hS]
  module

/-- The full contracted connection, derived algebraically from the actual six
Christoffel coefficients; no polar Laplacian formula is assumed. -/
lemma contract_normalizedConnection (J : ComplexStructure (Fin n)) {x : Space n}
    (hS : x ⬝ᵥ x ≠ 0) {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0)
    (u v : ℝ) (k : Fin n) :
    tensorContract (polarTensor J x A⁻¹ (A*q)⁻¹)
      (fun i j => normalizedConnectionCoeff J x A q u v k i j) =
      (((n:ℝ)-2)/A+1/(A*q)-((n:ℝ)-1)*(1+u)-v)/(x ⬝ᵥ x)*x k := by
  unfold normalizedConnectionCoeff
  rw [contract_connection J x _ (polarTensor_symmetric J x _ _) _
    (polarTensor_radial J hS _ _) (polarTensor_hopf J hS _ _), polarTensor_trace J hS]
  unfold normalAlpha normalBeta normalGamma normalEpsilon normalZeta
  congr 1
  field_simp
  ring

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

lemma contract_comm (M T : Mat n) : tensorContract M T = tensorContract T M := by
  simp only [tensorContract, mul_comm]

lemma contract_polarTensor (J : ComplexStructure (Fin n)) (x : Space n)
    (A D : ℝ) (T : Mat n) :
    tensorContract (polarTensor J x A D) T = A*T.trace+
      (1-A)/(x ⬝ᵥ x)*(x ⬝ᵥ (T *ᵥ x))+
      (D-A)/(x ⬝ᵥ x)*((J.matrix *ᵥ x) ⬝ᵥ (T *ᵥ (J.matrix *ᵥ x))) := by
  rw [contract_comm]
  simp only [polarTensor, contract_add, contract_smul, contract_rank, contract_identity]

lemma laplace_contract (g : SmoothMetric n) (f : Space n → ℝ) (x : Space n) :
    laplaceBeltrami g f x = tensorContract (g.coeff x)⁻¹ (hessian f x) -
      ∑ k, tensorContract (g.coeff x)⁻¹ (fun i j => christoffel g x k i j) * coordDeriv k f x := by
  simp only [laplaceBeltrami, tensorContract, hessian, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  calc
    _ = ∑ i, ∑ k, ∑ j, (g.coeff x)⁻¹ i j * (christoffel g x k i j * coordDeriv k f x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, (g.coeff x)⁻¹ i j * (christoffel g x k i j * coordDeriv k f x) := by
      rw [Finset.sum_comm]
    _ = _ := by simp only [mul_assoc]

lemma euler_expansion {f : Space n → ℝ} {x : Space n}
    (hf : ∀ j, DifferentiableAt ℝ (coordDeriv j f) x) (i : Fin n) :
    coordDeriv i (euler f) x = coordDeriv i f x +
      ∑ j, x j * coordDeriv i (coordDeriv j f) x := by
  unfold euler gradient dotProduct
  rw [coordDeriv_sum]
  · simp (disch := fun_prop) only [coordDeriv_mul, coordDeriv_coordinate]
    simp [Finset.sum_add_distrib, Matrix.one_apply, add_comm]
  · intro j _
    exact (differentiableAt_apply j x).mul (hf j)

lemma euler_twice {f : Space n → ℝ} {x : Space n}
    (hf : ∀ j, DifferentiableAt ℝ (coordDeriv j f) x) :
    euler (euler f) x = euler f x + x ⬝ᵥ ((hessian f x) *ᵥ x) := by
  simp only [euler, gradient, euler_expansion hf, dotProduct, Matrix.mulVec,
    hessian, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hopf_expansion (J : ComplexStructure (Fin n)) {f : Space n → ℝ} {x : Space n}
    (hf : ∀ j, DifferentiableAt ℝ (coordDeriv j f) x) (i : Fin n) :
    coordDeriv i (hopfDerivative J f) x =
      ∑ j, (J.matrix j i * coordDeriv j f x +
        (J.matrix *ᵥ x) j * coordDeriv i (coordDeriv j f) x) := by
  unfold hopfDerivative gradient dotProduct
  rw [coordDeriv_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [coordDeriv_mul (by unfold Matrix.mulVec dotProduct; fun_prop) (hf j), coordDeriv_linear]
    ring
  · intro j _
    exact (by fun_prop : DifferentiableAt ℝ (fun y => ∑ i, J.matrix j i*y i) x).mul (hf j)

lemma hopf_twice (J : ComplexStructure (Fin n)) {f : Space n → ℝ} {x : Space n}
    (hf : ∀ j, DifferentiableAt ℝ (coordDeriv j f) x) :
    hopfDerivative J (hopfDerivative J f) x =
      (J.matrix *ᵥ x) ⬝ᵥ ((hessian f x) *ᵥ (J.matrix *ᵥ x)) - euler f x := by
  let w := J.matrix *ᵥ x
  change (∑ i, w i * coordDeriv i (hopfDerivative J f) x) =
    w ⬝ᵥ ((hessian f x) *ᵥ w) - euler f x
  simp_rw [hopf_expansion J hf]
  change (∑ i, w i * ∑ j, (J.matrix j i * coordDeriv j f x +
    w j * coordDeriv i (coordDeriv j f) x)) = _
  simp only [Finset.sum_add_distrib, mul_add]
  have hfirst : (∑ i, w i * ∑ j, J.matrix j i*coordDeriv j f x) = -euler f x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hs (j : Fin n) : ∑ i, J.matrix j i*w i = -x j :=
      congrFun (J.square_mulVec x) j
    simp_rw [show ∀ i j, w i*(J.matrix j i*coordDeriv j f x) =
      J.matrix j i*w i*coordDeriv j f x by intros; ring]
    simp only [← Finset.sum_mul, hs]
    simp [euler, gradient, dotProduct, Finset.sum_neg_distrib]
  rw [hfirst]
  have hsecond : (∑ i, w i * ∑ j, w j*coordDeriv i (coordDeriv j f) x) =
      w ⬝ᵥ ((hessian f x) *ᵥ w) := by
    change (∑ i, w i * ∑ j, w j*coordDeriv i (coordDeriv j f) x) =
      ∑ i, w i * ∑ j, coordDeriv i (coordDeriv j f) x*w j
    simp only [mul_comm]
  rw [hsecond]
  ring

/-- The complete polar Laplacian identity, derived from the actual Cartesian
Hessian and Christoffels. This isolates the analytic bridge independently of
any spectral or harmonic-polynomial assumptions. -/
theorem laplace_polar (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    (f : Space n → ℝ) {x : Space n} (hS : x ⬝ᵥ x ≠ 0)
    {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0) (u v : ℝ)
    (hg : (g.coeff x)⁻¹ = polarTensor J x A⁻¹ (A*q)⁻¹)
    (hΓ : ∀ k i j, christoffel g x k i j = normalizedConnectionCoeff J x A q u v k i j)
    (hf : ∀ j, DifferentiableAt ℝ (coordDeriv j f) x) :
    (x ⬝ᵥ x)*laplaceBeltrami g f x =
      euler (euler f) x + ((n:ℝ)-2+((n:ℝ)-1)*u+v)*euler f x +
      A⁻¹*((x ⬝ᵥ x)*euclideanLaplacian f x-euler (euler f) x-((n:ℝ)-2)*euler f x)+
      ((A*q)⁻¹-A⁻¹)*hopfDerivative J (hopfDerivative J f) x := by
  rw [laplace_contract, hg]
  simp_rw [hΓ, contract_normalizedConnection J hS hA hq u v]
  rw [contract_polarTensor, euler_twice hf, hopf_twice J hf]
  have he : ∑ k, (((n:ℝ)-2)/A+1/(A*q)-((n:ℝ)-1)*(1+u)-v)/(x ⬝ᵥ x)*x k*
      coordDeriv k f x =
      (((n:ℝ)-2)/A+1/(A*q)-((n:ℝ)-1)*(1+u)-v)/(x ⬝ᵥ x)*euler f x := by
    simp only [euler, gradient, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he]
  unfold euclideanLaplacian
  field_simp
  ring

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {n : ℕ}

lemma coordDeriv_smooth {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (coordDeriv i f) := by
  exact (hf.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply contDiff_const

lemma euler_congr {f h : Space n → ℝ} {x : Space n} (he : f =ᶠ[𝓝 x] h) :
    euler f x = euler h x := by
  simp only [euler, gradient, dotProduct, coordDeriv_congr he]

lemma hopf_congr (J : ComplexStructure (Fin n)) {f h : Space n → ℝ} {x : Space n}
    (he : f =ᶠ[𝓝 x] h) : hopfDerivative J f x = hopfDerivative J h x := by
  simp only [hopfDerivative, gradient, dotProduct, coordDeriv_congr he]

lemma euler_mul {f h : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    euler (fun y => f y*h y) x = f x*euler h x+h x*euler f x := by
  simp only [euler, gradient, dotProduct, coordDeriv_mul hf hh, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma hopf_mul (J : ComplexStructure (Fin n)) {f h : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    hopfDerivative J (fun y => f y*h y) x =
      f x*hopfDerivative J h x+h x*hopfDerivative J f x := by
  simp only [hopfDerivative, gradient, dotProduct, coordDeriv_mul hf hh, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma coordDeriv_product_second {f h : Space n → ℝ} {x : Space n}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y)
    (hfi : ∀ i, DifferentiableAt ℝ (coordDeriv i f) x)
    (hhi : ∀ i, DifferentiableAt ℝ (coordDeriv i h) x) (i j : Fin n) :
    coordDeriv i (coordDeriv j (fun y => f y*h y)) x =
      f x*coordDeriv i (coordDeriv j h) x+h x*coordDeriv i (coordDeriv j f) x+
      coordDeriv i f x*coordDeriv j h x+coordDeriv j f x*coordDeriv i h x := by
  have he : coordDeriv j (fun y => f y*h y) =ᶠ[𝓝 x]
      (fun y => f y*coordDeriv j h y+h y*coordDeriv j f y) := by
    filter_upwards [hf,hh] with y hfy hhy using coordDeriv_mul hfy hhy j
  rw [coordDeriv_congr he,coordDeriv_add (f := fun y => f y*coordDeriv j h y)
    (h := fun y => h y*coordDeriv j f y) ((hf.self_of_nhds).mul (hhi j))
    ((hh.self_of_nhds).mul (hfi j)),coordDeriv_mul hf.self_of_nhds (hhi j),
    coordDeriv_mul hh.self_of_nhds (hfi j)]
  ring

lemma euclideanLaplacian_mul {f h : Space n → ℝ} {x : Space n}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y)
    (hfi : ∀ i, DifferentiableAt ℝ (coordDeriv i f) x)
    (hhi : ∀ i, DifferentiableAt ℝ (coordDeriv i h) x) :
    euclideanLaplacian (fun y => f y*h y) x =
      f x*euclideanLaplacian h x+h x*euclideanLaplacian f x+
      2*(gradient f x ⬝ᵥ gradient h x) := by
  simp only [euclideanLaplacian, hessian, Matrix.trace, Matrix.diag, gradient,
    dotProduct, coordDeriv_product_second hf hh hfi hhi, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring_nf
  rw [Finset.sum_mul]

lemma hopf_smooth (J : ComplexStructure (Fin n)) {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hopfDerivative J f) := by
  unfold hopfDerivative gradient dotProduct Matrix.mulVec dotProduct
  apply ContDiff.sum
  intro i _
  exact (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)).mul (coordDeriv_smooth hf i)

end HarmonicCounterexample.Berger

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Cartesian
open Matrix Berger
variable {n : ℕ}

lemma logProfile_differentiableAt {f f1 : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) {x : Space n} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y => f (logRadius y)) x :=
  (hf _).differentiableAt.comp x ((logRadius_smoothAt hx).differentiableAt (by simp))

lemma logProfile_coord_differentiableAt {f f1 f2 : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {x : Space n} (hx : x ≠ 0) (j : Fin n) :
    DifferentiableAt ℝ (coordDeriv j (fun y => f (logRadius y))) x := by
  have he : coordDeriv j (fun y => f (logRadius y)) =ᶠ[𝓝 x]
      (fun y => f1 (logRadius y)/(y ⬝ᵥ y)*y j) := by
    filter_upwards [eventually_ne_nhds hx] with y hy using coordDeriv_logProfile hy (hf _) j
  have hd : DifferentiableAt ℝ (fun y => f1 (logRadius y)/(y ⬝ᵥ y)*y j) x := by
    simpa only [div_eq_mul_inv] using
      (((logProfile_differentiableAt hf1 hx).fun_mul
        ((differentiableAt_radialSquare x).fun_inv (squareRadius_pos hx).ne')).fun_mul
        (differentiableAt_apply j x))
  exact hd.congr_of_eventuallyEq he

lemma logProfile_second {f f1 f2 : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {x : Space n} (hx : x ≠ 0) (i j : Fin n) :
    coordDeriv i (coordDeriv j (fun y => f (logRadius y))) x =
      (f2 (logRadius x)-2*f1 (logRadius x))*x i*x j/(x ⬝ᵥ x)^2+
      f1 (logRadius x)/(x ⬝ᵥ x)*(1 : Mat n) j i := by
  have he : coordDeriv j (fun y => f (logRadius y)) =ᶠ[𝓝 x]
      (fun y => f1 (logRadius y)/(y ⬝ᵥ y)*y j) := by
    filter_upwards [eventually_ne_nhds hx] with y hy using coordDeriv_logProfile hy (hf _) j
  have hS : x ⬝ᵥ x ≠ 0 := (squareRadius_pos hx).ne'
  rw [coordDeriv_congr he,
    coordDeriv_mul (f := fun y => f1 (logRadius y)/(y ⬝ᵥ y))
      ((logProfile_differentiableAt hf1 hx).fun_mul ((differentiableAt_radialSquare x).fun_inv hS))
      (differentiableAt_apply j x),
    coordDeriv_div (logProfile_differentiableAt hf1 hx) (differentiableAt_radialSquare x) hS,
    coordDeriv_logProfile hx (hf1 _),coordDeriv_radialSquare,coordDeriv_coordinate]
  field_simp
  ring

lemma euler_logProfile {f : ℝ → ℝ} {d : ℝ} {x : Space n}
    (hx : x ≠ 0) (hf : HasDerivAt f d (logRadius x)) :
    euler (fun y => f (logRadius y)) x = d := by
  change (∑ i, x i*coordDeriv i (fun y => f (logRadius y)) x) = d
  simp only [coordDeriv_logProfile hx hf]
  simp_rw [show ∀ i : Fin n, x i*(d/(x ⬝ᵥ x)*x i) = d/(x ⬝ᵥ x)*(x i*x i) by intros; ring]
  rw [← Finset.mul_sum]
  change d/(x ⬝ᵥ x)*(x ⬝ᵥ x) = d
  exact div_mul_cancel₀ _ (squareRadius_pos hx).ne'

lemma hopf_logProfile (J : ComplexStructure (Fin n)) {f : ℝ → ℝ} {d : ℝ}
    {x : Space n} (hx : x ≠ 0) (hf : HasDerivAt f d (logRadius x)) :
    hopfDerivative J (fun y => f (logRadius y)) x = 0 := by
  change (∑ i, (J.matrix *ᵥ x) i*coordDeriv i (fun y => f (logRadius y)) x) = 0
  simp only [coordDeriv_logProfile hx hf]
  simp_rw [show ∀ i : Fin n, (J.matrix *ᵥ x) i*(d/(x ⬝ᵥ x)*x i) =
    d/(x ⬝ᵥ x)*(x i*(J.matrix *ᵥ x) i) by intros; ring]
  rw [← Finset.mul_sum]
  change d/(x ⬝ᵥ x)*(x ⬝ᵥ (J.matrix *ᵥ x)) = 0
  rw [J.orthogonal_radial,mul_zero]

lemma laplacian_logProfile {f f1 f2 : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {x : Space n} (hx : x ≠ 0) :
    (x ⬝ᵥ x)*euclideanLaplacian (fun y => f (logRadius y)) x =
      f2 (logRadius x)+((n:ℝ)-2)*f1 (logRadius x) := by
  simp only [euclideanLaplacian,hessian,Matrix.trace,Matrix.diag,logProfile_second hf hf1 hx,
    Matrix.one_apply_eq, mul_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS : x ⬝ᵥ x ≠ 0 := (squareRadius_pos hx).ne'
  have hs : (∑ i : Fin n, (f2 (logRadius x)-2*f1 (logRadius x))*x i*x i/(x ⬝ᵥ x)^2) =
      (f2 (logRadius x)-2*f1 (logRadius x))/(x ⬝ᵥ x) := by
    simp_rw [show ∀ i : Fin n, (f2 (logRadius x)-2*f1 (logRadius x))*x i*x i/(x ⬝ᵥ x)^2 =
      (f2 (logRadius x)-2*f1 (logRadius x))/(x ⬝ᵥ x)^2*(x i*x i) by intros; ring]
    rw [← Finset.mul_sum]
    change _/(x ⬝ᵥ x)^2*(x ⬝ᵥ x) = _
    field_simp [hS]
  rw [hs]
  field_simp [hS]
  ring

end HarmonicCounterexample.Cartesian

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Cartesian
open Matrix Berger
variable {n : ℕ}

lemma euler_logProfile_mul {f f1 : ℝ → ℝ} {P : Space n → ℝ} {l : ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hP : ContDiff ℝ ∞ P)
    (hE : ∀ x, euler P x = l*P x) {x : Space n} (hx : x ≠ 0) :
    euler (fun y => f (logRadius y)*P y) x = (f1 (logRadius x)+l*f (logRadius x))*P x := by
  rw [euler_mul (logProfile_differentiableAt hf hx) (hP.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x),
    euler_logProfile hx (hf _),hE]
  ring

lemma euler_twice_logProfile_mul {f f1 f2 : ℝ → ℝ} {P : Space n → ℝ} {l : ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hP : ContDiff ℝ ∞ P) (hE : ∀ x, euler P x = l*P x)
    {x : Space n} (hx : x ≠ 0) :
    euler (euler (fun y => f (logRadius y)*P y)) x =
      (f2 (logRadius x)+2*l*f1 (logRadius x)+l^2*f (logRadius x))*P x := by
  have he : euler (fun y => f (logRadius y)*P y) =ᶠ[𝓝 x]
      (fun y => (f1 (logRadius y)+l*f (logRadius y))*P y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy using euler_logProfile_mul hf hP hE hy
  rw [euler_congr he]
  have hd (t : ℝ) : HasDerivAt (fun t => f1 t+l*f t) (f2 t+l*f1 t) t :=
    (hf1 t).fun_add ((hf t).const_mul l)
  rw [euler_logProfile_mul hd hP hE hx]
  ring

lemma hopf_logProfile_mul (J : ComplexStructure (Fin n)) {f f1 : ℝ → ℝ}
    {P : Space n → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) (hP : ContDiff ℝ ∞ P)
    {x : Space n} (hx : x ≠ 0) :
    hopfDerivative J (fun y => f (logRadius y)*P y) x = f (logRadius x)*hopfDerivative J P x := by
  rw [hopf_mul J (logProfile_differentiableAt hf hx) (hP.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x),
    hopf_logProfile J hx (hf _),mul_zero,add_zero]

lemma hopf_twice_logProfile_mul (J : ComplexStructure (Fin n)) {f f1 : ℝ → ℝ}
    {P : Space n → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) (hP : ContDiff ℝ ∞ P)
    {x : Space n} (hx : x ≠ 0) :
    hopfDerivative J (hopfDerivative J (fun y => f (logRadius y)*P y)) x =
      f (logRadius x)*hopfDerivative J (hopfDerivative J P) x := by
  have he : hopfDerivative J (fun y => f (logRadius y)*P y) =ᶠ[𝓝 x]
      (fun y => f (logRadius y)*hopfDerivative J P y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy using hopf_logProfile_mul J hf hP hy
  rw [hopf_congr J he,hopf_logProfile_mul J hf (hopf_smooth J hP) hx]

lemma gradient_logProfile_dot {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (P : Space n → ℝ) {x : Space n} (hx : x ≠ 0) :
    Berger.gradient (fun y => f (logRadius y)) x ⬝ᵥ Berger.gradient P x =
      f1 (logRadius x)/(x ⬝ᵥ x)*euler P x := by
  change (∑ i,coordDeriv i (fun y => f (logRadius y)) x*coordDeriv i P x) = _
  simp only [coordDeriv_logProfile hx (hf _)]
  simp only [mul_assoc,← Finset.mul_sum]
  rfl

lemma euclideanLaplacian_logProfile_mul {f f1 f2 : ℝ → ℝ} {P : Space n → ℝ} {l : ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hP : ContDiff ℝ ∞ P) (hE : ∀ x, euler P x = l*P x)
    (hH : ∀ x, euclideanLaplacian P x = 0) {x : Space n} (hx : x ≠ 0) :
    (x ⬝ᵥ x)*euclideanLaplacian (fun y => f (logRadius y)*P y) x =
      (f2 (logRadius x)+((n:ℝ)-2+2*l)*f1 (logRadius x))*P x := by
  have hfn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => f (logRadius y)) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy using logProfile_differentiableAt hf hy
  rw [euclideanLaplacian_mul hfn (Filter.Eventually.of_forall (hP.differentiable (by simp)))
    (logProfile_coord_differentiableAt hf hf1 hx)
    (fun i => (coordDeriv_smooth hP i).differentiable (by simp) x),hH,mul_zero,zero_add,
    gradient_logProfile_dot hf P hx,hE]
  have hd := laplacian_logProfile hf hf1 hx
  have hS : x ⬝ᵥ x ≠ 0 := (squareRadius_pos hx).ne'
  field_simp
  rw [hd]
  ring

lemma coordDeriv_product_differentiableAt {f h : Space n → ℝ} {x : Space n}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y)
    (hfi : ∀ i, DifferentiableAt ℝ (coordDeriv i f) x)
    (hhi : ∀ i, DifferentiableAt ℝ (coordDeriv i h) x) (j : Fin n) :
    DifferentiableAt ℝ (coordDeriv j (fun y => f y*h y)) x := by
  have he : coordDeriv j (fun y => f y*h y) =ᶠ[𝓝 x]
      (fun y => f y*coordDeriv j h y+h y*coordDeriv j f y) := by
    filter_upwards [hf,hh] with y hfy hhy using coordDeriv_mul hfy hhy j
  exact ((hf.self_of_nhds.fun_mul (hhi j)).fun_add
    (hh.self_of_nhds.fun_mul (hfi j))).congr_of_eventuallyEq he

/-- The actual Cartesian Laplace--Beltrami operator on a radial coefficient
 times a homogeneous harmonic polynomial. Every derivative in this statement
 is the genuine Fréchet/coordinate derivative, not a spectral placeholder. -/
theorem laplace_homogeneous_profile (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {f f1 f2 : ℝ → ℝ} {P : Space n → ℝ} {l : ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hP : ContDiff ℝ ∞ P) (hE : ∀ x, euler P x = l*P x)
    (hH : ∀ x, euclideanLaplacian P x = 0) {x : Space n} (hx : x ≠ 0)
    {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0) (u v : ℝ)
    (hg : (g.coeff x)⁻¹ = polarTensor J x A⁻¹ (A*q)⁻¹)
    (hΓ : ∀ k i j, christoffel g x k i j = normalizedConnectionCoeff J x A q u v k i j) :
    (x ⬝ᵥ x)*laplaceBeltrami g (fun y => f (logRadius y)*P y) x =
      (f2 (logRadius x)+(2*l+(n:ℝ)-2+((n:ℝ)-1)*u+v)*f1 (logRadius x)+
        (l^2+((n:ℝ)-2+((n:ℝ)-1)*u+v)*l-A⁻¹*l*(l+(n:ℝ)-2))*f (logRadius x))*P x+
        ((A*q)⁻¹-A⁻¹)*f (logRadius x)*hopfDerivative J (hopfDerivative J P) x := by
  have hfn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => f (logRadius y)) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy using logProfile_differentiableAt hf hy
  rw [laplace_polar g J _ (squareRadius_pos hx).ne' hA hq u v hg hΓ
    (coordDeriv_product_differentiableAt hfn
      (Filter.Eventually.of_forall (hP.differentiable (by simp)))
      (logProfile_coord_differentiableAt hf hf1 hx)
      (fun i => (coordDeriv_smooth hP i).differentiable (by simp) x)),
    euler_twice_logProfile_mul hf hf1 hP hE hx,euler_logProfile_mul hf hP hE hx,
    hopf_twice_logProfile_mul J hf hP hx,
    euclideanLaplacian_logProfile_mul hf hf1 hP hE hH hx]
  ring

end HarmonicCounterexample.Cartesian

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample.Cartesian
open Matrix Berger
variable {n : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma regularCoefficient_deriv {l t : ℝ} {Y Y1 : ℝ → ι → ℝ}
    (hY : ∀ i, HasDerivAt (fun s => Y s i) (Y1 t i) t) (i : ι) :
    HasDerivAt (regularCoefficient l Y i)
      (Real.exp (-l*t)*(Y1 t i-l*Y t i)) t := by
  have he : HasDerivAt (fun s => Real.exp (-l*s)) (-l*Real.exp (-l*t)) t := by
    convert (((hasDerivAt_id t).const_mul (-l)).exp) using 1 <;> first | rfl | simp [mul_comm]
  convert he.fun_mul (hY i) using 1 <;> first | rfl | ring

omit [Fintype ι] in
lemma regularCoefficient_second {l t : ℝ} {Y Y1 Y2 : ℝ → ι → ℝ}
    (hY : ∀ i, HasDerivAt (fun s => Y s i) (Y1 t i) t)
    (hY1 : ∀ i, HasDerivAt (fun s => Y1 s i) (Y2 t i) t) (i : ι) :
    HasDerivAt (fun s => Real.exp (-l*s)*(Y1 s i-l*Y s i))
      (Real.exp (-l*t)*(Y2 t i-2*l*Y1 t i+l^2*Y t i)) t := by
  have h := regularCoefficient_deriv (l := l)
    (Y := fun s i => Y1 s i-l*Y s i)
    (Y1 := fun s i => Y2 s i-l*Y1 s i)
    (fun i => (hY1 i).fun_sub ((hY i).const_mul l)) i
  convert h using 1 <;> first | rfl | ring

omit [Fintype ι] in
lemma regularCoefficient_core {l : ℝ} {Y : ℝ → ι → ℝ} {c : ι → ℝ}
    (hc : ∀ t ≤ 0, Y t = Real.exp (l*t) • c) {t : ℝ} (ht : t ≤ 0) (i : ι) :
    regularCoefficient l Y i t = c i := by
  simp only [regularCoefficient,hc t ht,Pi.smul_apply,smul_eq_mul,← mul_assoc,← Real.exp_add]
  simp

lemma synthesized_smooth {l : ℝ} {P : ι → Space n → ℝ} {Y : ℝ → ι → ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hY : ContDiff ℝ ∞ Y) {c : ι → ℝ}
    (hc : ∀ t ≤ 0, Y t = Real.exp (l*t) • c) :
    ContDiff ℝ ∞ (synthesized l P Y) := by
  have hf (i : ι) : ContDiff ℝ ∞ (regularCoefficient l Y i) :=
    (contDiff_const.mul contDiff_id).exp.mul ((contDiff_apply ℝ ℝ i).comp hY)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have he : synthesized l P Y =ᶠ[𝓝 (0 : Space n)] (fun y => ∑ i, c i*P i y) := by
      have hr : ∀ᶠ y : Space n in 𝓝 0, squareRadius y < 1 :=
        squareRadius_smooth.continuous.continuousAt.eventually (eventually_lt_nhds (by simp))
      filter_upwards [hr] with y hy
      have ht : logRadius y ≤ 0 := by
        unfold logRadius
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (Real.log_nonpos (squareRadius_nonneg y) hy.le)
      exact Finset.sum_congr rfl fun i _ => by rw [regularCoefficient_core hc ht]
    exact ((ContDiff.sum fun i _ => contDiff_const.mul (hP i)).contDiffAt).congr_of_eventuallyEq he
  · exact ContDiffAt.sum fun i _ => ((hf i).contDiffAt.comp x (logRadius_smoothAt hx)).mul
      (hP i).contDiffAt

lemma laplace_sum (g : SmoothMetric n) {P : ι → Space n → ℝ} {x : Space n}
    (hP : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (P i) y)
    (hPi : ∀ i j, DifferentiableAt ℝ (coordDeriv j (P i)) x) :
    laplaceBeltrami g (fun y => ∑ a, P a y) x = ∑ a, laplaceBeltrami g (P a) x := by
  have he (j : Fin n) : coordDeriv j (fun y => ∑ a, P a y) =ᶠ[𝓝 x]
      (fun y => ∑ a, coordDeriv j (P a) y) := by
    have h := (Filter.eventually_all.2 hP)
    filter_upwards [h] with y hy
    exact coordDeriv_sum Finset.univ (fun a _ => hy a) j
  have hsecond (i j : Fin n) : coordDeriv i (coordDeriv j (fun y => ∑ a, P a y)) x =
      ∑ a, coordDeriv i (coordDeriv j (P a)) x := by
    rw [coordDeriv_congr (he j),coordDeriv_sum Finset.univ (fun a _ => hPi a j)]
  have hfirst (i : Fin n) : coordDeriv i (fun y => ∑ a, P a y) x =
      ∑ a, coordDeriv i (P a) x := (he i).self_of_nhds
  have hconn (i j : Fin n) : (∑ k, christoffel g x k i j*(∑ a,coordDeriv k (P a) x)) =
      ∑ a, ∑ k, christoffel g x k i j*coordDeriv k (P a) x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [laplaceBeltrami,hsecond,hfirst]
  simp only [hconn,← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [Fintype ι] in
lemma laplace_regular_term (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {Y Y1 Y2 : ℝ → ι → ℝ} {P : Space n → ℝ} {l : ℝ}
    (hY : ∀ t i, HasDerivAt (fun s => Y s i) (Y1 t i) t)
    (hY1 : ∀ t i, HasDerivAt (fun s => Y1 s i) (Y2 t i) t)
    (hP : ContDiff ℝ ∞ P) (hE : ∀ x, euler P x = l*P x)
    (hH : ∀ x, euclideanLaplacian P x = 0) {x : Space n} (hx : x ≠ 0)
    {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0) (u v : ℝ)
    (hg : (g.coeff x)⁻¹ = polarTensor J x A⁻¹ (A*q)⁻¹)
    (hΓ : ∀ k i j, christoffel g x k i j = normalizedConnectionCoeff J x A q u v k i j)
    (i : ι) :
    (x ⬝ᵥ x)*laplaceBeltrami g (fun y => regularCoefficient l Y i (logRadius y)*P y) x =
      Real.exp (-l*logRadius x)*
        ((Y2 (logRadius x) i+((n:ℝ)-2+((n:ℝ)-1)*u+v)*Y1 (logRadius x) i-
          A⁻¹*l*(l+(n:ℝ)-2)*Y (logRadius x) i)*P x+
          ((A*q)⁻¹-A⁻¹)*Y (logRadius x) i*hopfDerivative J (hopfDerivative J P) x) := by
  rw [laplace_homogeneous_profile g J
    (fun t => regularCoefficient_deriv (hY t) i)
    (fun t => regularCoefficient_second (hY t) (hY1 t) i) hP hE hH hx hA hq u v hg hΓ]
  simp only [regularCoefficient]
  ring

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

lemma speed_continuous {n : ℕ} (g : SmoothMetric n) {γ : ℝ → Space n}
    (hγ : ContDiff ℝ 1 γ) : Continuous (speed g γ) := by
  apply Real.continuous_sqrt.comp
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (((g.smooth i j).continuous.comp hγ.continuous).mul
    ((continuous_apply i).comp hγ.continuous_deriv_one)).mul
      ((continuous_apply j).comp hγ.continuous_deriv_one)

lemma pathLength_nonneg {n : ℕ} (g : SmoothMetric n) (γ : ℝ → Space n) :
    0 ≤ pathLength g γ := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t _
  exact Real.sqrt_nonneg _

lemma pathLength_bddBelow {n : ℕ} (g : SmoothMetric n) (x y : Space n) :
    BddBelow {L : ℝ | ∃ γ : ℝ → Space n,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = pathLength g γ} := by
  refine ⟨0, ?_⟩
  rintro L ⟨γ, _, _, _, rfl⟩
  exact pathLength_nonneg g γ

lemma line_smooth {n : ℕ} (x y : Space n) :
    ContDiff ℝ 1 (fun t : ℝ => x + t • (y-x)) := by fun_prop

lemma line_deriv {n : ℕ} (x y : Space n) (t : ℝ) :
    deriv (fun t : ℝ => x + t • (y-x)) t = y-x := by
  have h := ((hasDerivAt_id t).smul_const (y-x)).const_add x
  simpa using h.deriv

lemma pathLength_set_nonempty {n : ℕ} (g : SmoothMetric n) (x y : Space n) :
    {L : ℝ | ∃ γ : ℝ → Space n,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = pathLength g γ}.Nonempty := by
  refine ⟨_, (fun t : ℝ => x + t • (y-x)), line_smooth x y, ?_, ?_, rfl⟩ <;> simp

/-- Lower length comparison is proved for every admitted path. -/
lemma norm_sub_le_length {n : ℕ} (g : SmoothMetric n) {a : ℝ} (ha : 0 < a)
    (hlower : ∀ x v, a^2 * ‖v‖^2 ≤ quadratic g x v)
    {γ : ℝ → Space n} (hγ : ContDiff ℝ 1 γ) :
    ‖γ 1 - γ 0‖ ≤ pathLength g γ / a := by
  have hspeed : ∀ t, ‖deriv γ t‖ ≤ speed g γ t / a := by
    intro t
    apply (le_div_iff₀ ha).2
    rw [mul_comm]
    apply (Real.le_sqrt (by positivity) (by nlinarith [hlower (γ t) (deriv γ t)])).2
    nlinarith [hlower (γ t) (deriv γ t)]
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le (a := (0:ℝ)) (b := 1)
    (by norm_num) hγ.continuous.continuousOn
    (hγ.differentiable (by norm_num)).differentiableOn
    (Filter.Eventually.of_forall (fun t _ => hspeed t))
    (((speed_continuous g hγ).div_const a).intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_div, pathLength, speed, quadratic] using hi

lemma lower_distance {n : ℕ} (g : SmoothMetric n) {a : ℝ} (ha : 0 < a)
    (hlower : ∀ x v, a^2 * ‖v‖^2 ≤ quadratic g x v) (x y : Space n) :
    a * ‖y-x‖ ≤ distance g x y := by
  apply le_csInf (pathLength_set_nonempty g x y)
  rintro L ⟨γ, hγ, h0, h1, rfl⟩
  have h := (le_div_iff₀ ha).1 (norm_sub_le_length g ha hlower hγ)
  simpa only [h0, h1, mul_comm] using h

/-- Upper length comparison uses the genuine straight Cartesian path. -/
lemma upper_distance {n : ℕ} (g : SmoothMetric n) {b : ℝ} (hb : 0 ≤ b)
    (hupper : ∀ x v, quadratic g x v ≤ b^2 * ‖v‖^2) (x y : Space n) :
    distance g x y ≤ b * ‖y-x‖ := by
  let γ : ℝ → Space n := fun t => x + t • (y-x)
  have hγ : ContDiff ℝ 1 γ := line_smooth x y
  have hd : ∀ t, deriv γ t = y-x := line_deriv x y
  have hpath : distance g x y ≤ pathLength g γ := by
    apply csInf_le (pathLength_bddBelow g x y)
    exact ⟨γ, hγ, by simp [γ], by simp [γ], rfl⟩
  apply hpath.trans
  have hspeed : ∀ t, speed g γ t ≤ b * ‖y-x‖ := by
    intro t
    unfold speed
    rw [hd t]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [hupper (γ t) (y-x)]
  have hi := intervalIntegral.integral_mono (μ := volume) (a := (0:ℝ)) (b := 1) (by norm_num)
    (speed_continuous g hγ |>.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) hspeed
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, pathLength, speed, quadratic] using hi

/-- Uniform equivalence with the Cartesian norm gives genuine intrinsic
completeness, with the exact sequence definition in the frozen target. -/
theorem complete_of_uniform_bounds {n : ℕ} (g : SmoothMetric n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlower : ∀ x v, a^2 * ‖v‖^2 ≤ quadratic g x v)
    (hupper : ∀ x v, quadratic g x v ≤ b^2 * ‖v‖^2) : Complete g := by
  intro z hz
  have hc : CauchySeq z := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := hz (a*ε) (mul_pos ha hε)
    refine ⟨N, ?_⟩
    intro p hp q hq
    have h := (lower_distance g ha hlower (z p) (z q)).trans_lt (hN p hp q hq)
    have hh := (mul_lt_mul_iff_right₀ ha).1 h
    simpa only [dist_eq_norm, norm_sub_rev] using hh
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, ?_⟩
  intro ε hε
  have he := (Metric.tendsto_atTop.1 hx) (ε/b) (div_pos hε hb)
  obtain ⟨N, hN⟩ := he
  refine ⟨N, ?_⟩
  intro p hp
  have hu := upper_distance g hb.le hupper (z p) x
  have hn : ‖x-z p‖ < ε/b := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN p hp
  apply hu.trans_lt
  simpa only [mul_comm] using (lt_div_iff₀ hb).1 hn

end HarmonicCounterexample

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample
open Matrix Cartesian

lemma quadratic_eq_dot {n : ℕ} (g : SmoothMetric n) (x v : Space n) :
    quadratic g x v = v ⬝ᵥ (g.coeff x *ᵥ v) := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma quadratic_nonneg {n : ℕ} (g : SmoothMetric n) (x v : Space n) :
    0 ≤ quadratic g x v := by
  rw [quadratic_eq_dot]
  simpa only [star_trivial] using (g.positive x).posSemidef.dotProduct_mulVec_nonneg v

/-- Positivity and the exact radial eigenvector give the angular-gradient
bound. This is a quadratic-form Cauchy-Schwarz argument, not geodesic lore. -/
lemma radial_gram_bound {n : ℕ} (g : SmoothMetric n)
    (hrad : ∀ x, g.coeff x *ᵥ x = x) (x v : Space n) :
    (x ⬝ᵥ v)^2 ≤ squareRadius x * quadratic g x v := by
  by_cases hx : x = 0
  · simp [hx]
  have hs := squareRadius_pos hx
  have hsym : (g.coeff x)ᵀ = g.coeff x :=
    (Matrix.isHermitian_iff_isSymm.1 (g.positive x).isHermitian)
  have hcross : x ⬝ᵥ (g.coeff x *ᵥ v) = x ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hrad]
  have hvx : v ⬝ᵥ x = x ⬝ᵥ v := dotProduct_comm _ _
  have hp := (g.positive x).posSemidef.dotProduct_mulVec_nonneg
    (v - ((x ⬝ᵥ v) / squareRadius x) • x)
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    hrad x, hcross, hvx, smul_eq_mul] at hp
  change 0 ≤ v ⬝ᵥ (g.coeff x *ᵥ v) - (x ⬝ᵥ v / squareRadius x) * (x ⬝ᵥ v) -
    (x ⬝ᵥ v / squareRadius x) * (x ⬝ᵥ v -
      (x ⬝ᵥ v / squareRadius x) * squareRadius x) at hp
  rw [div_mul_cancel₀ _ hs.ne', sub_self, mul_zero, sub_zero] at hp
  rw [quadratic_eq_dot]
  have h := (mul_nonneg_iff_of_pos_right hs).2 hp
  field_simp at h
  nlinarith

lemma squareRadius_hasDerivAt {n : ℕ} {γ : ℝ → Space n} {γ' : Space n} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => squareRadius (γ s)) (2 * (γ t ⬝ᵥ γ')) t := by
  have hi i := hasDerivAt_pi.1 hγ i
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).fun_mul (hi i))
  have he : 2 * (γ t ⬝ᵥ γ') = ∑ i, (γ' i * γ t i + γ t i * γ' i) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  exact h

/-- Radius regularization removes the nondifferentiability at EVERY crossing
of the origin, so the lower distance estimate applies to all admitted paths. -/
lemma regularized_radius_length {n : ℕ} (g : SmoothMetric n)
    (hrad : ∀ x, g.coeff x *ᵥ x = x) {γ : ℝ → Space n}
    (hγ : ContDiff ℝ 1 γ) {ε : ℝ} (hε : 0 < ε) :
    |Real.sqrt (squareRadius (γ 1)+ε) - Real.sqrt (squareRadius (γ 0)+ε)| ≤
      pathLength g γ := by
  let f : ℝ → ℝ := fun t => Real.sqrt (squareRadius (γ t)+ε)
  have hp t : 0 < squareRadius (γ t) + ε := by linarith [squareRadius_nonneg (γ t)]
  have hd t : HasDerivAt f
      ((γ t ⬝ᵥ deriv γ t) / Real.sqrt (squareRadius (γ t)+ε)) t := by
    have h := ((squareRadius_hasDerivAt
      ((hγ.differentiable (by norm_num)) t).hasDerivAt).add_const ε).sqrt (hp t).ne'
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hf : Continuous f := by
    exact Real.continuous_sqrt.comp ((squareRadius_smooth.continuous.comp hγ.continuous).add
      continuous_const)
  have hspeed t : ‖deriv f t‖ ≤ speed g γ t := by
    rw [(hd t).deriv, Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, div_pow, Real.sq_sqrt (hp t).le]
    apply (div_le_iff₀ (hp t)).2
    have h := radial_gram_bound g hrad (γ t) (deriv γ t)
    have hq := quadratic_nonneg g (γ t) (deriv γ t)
    nlinarith
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le (a := (0:ℝ)) (b := 1)
    (by norm_num) hf.continuousOn (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall (fun t _ => hspeed t))
    ((speed_continuous g hγ).intervalIntegrable 0 1)
  simpa only [f, Real.norm_eq_abs, speed, quadratic, pathLength] using h

lemma radial_length_lower {n : ℕ} (g : SmoothMetric n)
    (hrad : ∀ x, g.coeff x *ᵥ x = x) {γ : ℝ → Space n}
    (hγ : ContDiff ℝ 1 γ) :
    |radius (γ 1)-radius (γ 0)| ≤ pathLength g γ := by
  have ht : Tendsto (fun ε : ℝ =>
      |Real.sqrt (squareRadius (γ 1)+ε) - Real.sqrt (squareRadius (γ 0)+ε)|)
      (𝓝[>] 0) (𝓝 |radius (γ 1)-radius (γ 0)|) := by
    have hc : Continuous (fun ε : ℝ =>
      |Real.sqrt (squareRadius (γ 1)+ε) - Real.sqrt (squareRadius (γ 0)+ε)|) := by
      fun_prop
    simpa only [add_zero, radius] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact regularized_radius_length g hrad hγ hε

lemma radius_le_distance {n : ℕ} (g : SmoothMetric n)
    (hrad : ∀ x, g.coeff x *ᵥ x = x) (x : Space n) :
    radius x ≤ distance g 0 x := by
  apply le_csInf (pathLength_set_nonempty g 0 x)
  rintro L ⟨γ, hγ, h0, h1, rfl⟩
  have h := radial_length_lower g hrad hγ
  simpa only [h0, h1, radius_zero, sub_zero, abs_of_nonneg (radius_nonneg x)] using h

lemma radial_line_length {n : ℕ} (g : SmoothMetric n)
    (hrad : ∀ x, g.coeff x *ᵥ x = x) (hzero : g.coeff 0 = 1) (x : Space n) :
    pathLength g (fun t : ℝ => t • x) = radius x := by
  have hd t : deriv (fun t : ℝ => t • x) t = x := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const x).deriv
  have he (t : ℝ) : quadratic g (t • x) x = squareRadius x := by
    rw [quadratic_eq_dot]
    by_cases ht : t = 0
    · simp [ht, hzero, squareRadius]
    · have h := hrad (t • x)
      rw [Matrix.mulVec_smul] at h
      have hm : g.coeff (t • x) *ᵥ x = x := (smul_right_injective _ ht) h
      rw [hm]
      rfl
  unfold pathLength
  change (∫ t in (0:ℝ)..1, Real.sqrt (quadratic g (t • x)
      (deriv (fun t : ℝ => t • x) t))) = radius x
  simp [hd, he, radius]

/-- Exact intrinsic radial distance for the smooth polar extension. -/
theorem distance_origin_eq_radius {n : ℕ} (g : SmoothMetric n)
    (hrad : ∀ x, g.coeff x *ᵥ x = x) (hzero : g.coeff 0 = 1) (x : Space n) :
    distance g 0 x = radius x := by
  apply le_antisymm _ (radius_le_distance g hrad x)
  rw [← radial_line_length g hrad hzero x]
  apply csInf_le (pathLength_bddBelow g 0 x)
  refine ⟨(fun t : ℝ => t • x), by fun_prop, by simp, by simp, rfl⟩

end HarmonicCounterexample

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample
open Cartesian MeasureTheory.Measure
open scoped Pointwise

lemma radius_smul {n : ℕ} (c : ℝ) (x : Space n) : radius (c • x) = |c| * radius x := by
  have hs : squareRadius (c • x) = c^2 * squareRadius x := by
    simp only [squareRadius, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [radius, hs, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

lemma radialBall_measurable (n : ℕ) (R : ℝ) : MeasurableSet (radialBall n R) :=
  (isOpen_lt radius_continuous continuous_const).measurableSet

lemma omega_eq_radialBall (n : ℕ) : omega n = volume (radialBall n 1) := by
  unfold omega
  congr 1
  ext x
  have hr := radius_sq x
  have hp := radius_nonneg x
  simp only [radialBall, Set.mem_ofPred_eq]
  simp only [squareRadius, dotProduct, ← pow_two] at hr
  constructor <;> intro h <;> nlinarith

lemma omega_pos (n : ℕ) : 0 < omega n := by
  rw [omega_eq_radialBall]
  exact (isOpen_lt radius_continuous continuous_const).measure_pos volume
    ⟨0, by simp⟩

lemma omega_ne_top (n : ℕ) : omega n ≠ (∞ : ℝ≥0∞) := by
  rw [omega_eq_radialBall]
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (show radialBall n 1 ⊆ {x | radius x ≤ 1} from
    fun x h => (show radius x < 1 from h).le))
  exact (radius_sublevel_compact 1).measure_lt_top

lemma lintegral_comp_smul {n : ℕ} {R : ℝ} (hR : 0 < R)
    (f : Space n → ℝ≥0∞) :
    (∫⁻ x, f (R • x) ∂volume) = (ENNReal.ofReal (R^n))⁻¹ * ∫⁻ x, f x ∂volume := by
  let e : Space n ≃ᵐ Space n := (Homeomorph.smul (isUnit_iff_ne_zero.2 hR.ne').unit).toMeasurableEquiv
  change (∫⁻ x, f (e x) ∂volume) = _
  rw [← lintegral_map_equiv f e]
  change (∫⁻ y, f y ∂Measure.map (fun x : Space n => R • x) volume) = _
  rw [map_addHaar_smul volume hR.ne', lintegral_smul_measure]
  congr 1
  simp only [Space, Module.finrank_pi, Fintype.card_fin]
  rw [abs_of_pos (inv_pos.2 (pow_pos hR _)), ENNReal.ofReal_inv_of_pos (pow_pos hR _)]

/-- Change of variables is carried out on the actual Cartesian volume,
not an assumed polar volume formula. -/
lemma radial_integral_scale {n : ℕ} {R : ℝ} (hR : 0 < R)
    (f : Space n → ℝ≥0∞) :
    (∫⁻ x in radialBall n R, f x ∂volume) = ENNReal.ofReal (R^n) *
      ∫⁻ x in radialBall n 1, f (R • x) ∂volume := by
  have h := lintegral_comp_smul hR ((radialBall n R).indicator f)
  have he : (fun x => (radialBall n R).indicator f (R • x)) =
      (radialBall n 1).indicator (fun x => f (R • x)) := by
    ext x
    have hm : R • x ∈ radialBall n R ↔ x ∈ radialBall n 1 := by
      simp only [radialBall, Set.mem_ofPred_eq, radius_smul, abs_of_pos hR]
      rw [mul_lt_iff_lt_one_right hR]
    by_cases hx : x ∈ radialBall n 1
    · rw [Set.indicator_of_mem (hm.2 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hm.1 hx), Set.indicator_of_notMem hx]
  rw [he, lintegral_indicator (radialBall_measurable n 1),
    lintegral_indicator (radialBall_measurable n R)] at h
  rw [h, ← mul_assoc, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_ne_zero_iff.2 (pow_pos hR _)) ENNReal.ofReal_ne_top, one_mul]

lemma radial_integral_ratio {n : ℕ} {R : ℝ} (hR : 0 < R)
    (f : Space n → ℝ≥0∞) :
    (∫⁻ x in radialBall n R, f x ∂volume) / (omega n * ENNReal.ofReal (R^n)) =
      (∫⁻ x in radialBall n 1, f (R • x) ∂volume) / omega n := by
  rw [radial_integral_scale hR, mul_comm (omega n), ENNReal.mul_div_mul_left _ _
    (ENNReal.ofReal_ne_zero_iff.2 (pow_pos hR _)) ENNReal.ofReal_ne_top]

end HarmonicCounterexample

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample
open Cartesian

/-- A change-of-variables dominated convergence proof of the actual Cartesian
volume-ratio limit. The only exceptional ray is the null singleton at the origin. -/
theorem radial_integral_ratio_limit {n : ℕ} (hn : 0 < n)
    {f : Space n → ℝ≥0∞} (hf : Measurable f) {C A : ℝ≥0∞}
    (hC : C ≠ (∞ : ℝ≥0∞)) (hbound : ∀ x, f x ≤ C)
    (hlim : ∀ x ≠ 0, Tendsto (fun R : ℝ => f (R • x)) atTop (𝓝 A)) :
    Tendsto (fun R : ℝ => (∫⁻ x in radialBall n R, f x ∂volume) /
      (omega n * ENNReal.ofReal (R^n))) atTop (𝓝 A) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnull : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (0 : Space n))
  have hi := tendsto_lintegral_filter_of_dominated_convergence
    (μ := volume.restrict (radialBall n 1)) (fun _ : Space n => C)
    (F := fun R : ℝ => fun x : Space n => f (R • x)) (f := fun _ => A)
    (Eventually.of_forall fun R => hf.comp (continuous_const_smul R).measurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => hbound (R • x))
    (by simpa only [lintegral_const, Measure.restrict_apply_univ,
      ← omega_eq_radialBall] using ENNReal.mul_ne_top hC (omega_ne_top n))
    ((ae_restrict_of_ae hnull).mono fun x hx => hlim x hx)
  simp only [lintegral_const, Measure.restrict_apply_univ, ← omega_eq_radialBall] at hi
  have hd := (ENNReal.continuous_div_const (omega n) (omega_pos n).ne').tendsto
    (A * omega n) |>.comp hi
  rw [ENNReal.mul_div_cancel_right (omega_pos n).ne' (omega_ne_top n)] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (radial_integral_ratio hR f).symm

/-- Radial profiles converging along logarithmic radius converge on every
nonzero dilated ray, with no assertion at the origin. -/
lemma profile_scaling_limit {n : ℕ} {a : ℝ → ℝ} {A : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) {x : Space n} (hx : x ≠ 0) :
    Tendsto (fun R : ℝ => a (logRadius (R • x))) atTop (𝓝 A) := by
  have hr : Tendsto (fun R : ℝ => R * radius x) atTop atTop :=
    tendsto_id.atTop_mul_const (radius_pos hx)
  have hl := ha.comp (Real.tendsto_log_atTop.comp hr)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [Function.comp_apply, logRadius_eq_log_radius, radius_smul, abs_of_pos hR]

/-- Abstract geometric interface for the exact metric volume definition. -/
theorem metric_avr_of_density {n : ℕ} (hn : 0 < n) (g : SmoothMetric n)
    (hd : ∀ x, distance g 0 x = radius x) {A C : ℝ}
    (hA : 0 < A) (hA1 : A < 1)
    (hC : ∀ x, Real.sqrt (g.coeff x).det ≤ C)
    (hlim : ∀ x ≠ 0, Tendsto
      (fun R : ℝ => Real.sqrt (g.coeff (R • x)).det) atTop (𝓝 A)) :
    PositiveSubunitAVR g := by
  refine ⟨A, hA, hA1, ?_⟩
  have hm : Measurable (fun x => ENNReal.ofReal (Real.sqrt (g.coeff x).det)) := by
    apply ENNReal.continuous_ofReal.measurable.comp
    apply Real.continuous_sqrt.measurable.comp
    exact (continuous_pi fun i => continuous_pi fun j =>
      (g.smooth i j).continuous).matrix_det.measurable
  have hv := radial_integral_ratio_limit hn hm ENNReal.ofReal_ne_top
    (fun x => ENNReal.ofReal_le_ofReal (hC x)) (fun x hx => ENNReal.tendsto_ofReal (hlim x hx))
  simpa only [ballVolume, hd, radialBall] using hv

end HarmonicCounterexample

end

noncomputable section
open Matrix Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma det_one_add_rank_one (u v : ι → ℝ) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  have h : replicateCol Unit u * replicateRow Unit v = vecMulVec u v := by
    ext i j
    simp [Matrix.mul_apply, replicateCol, replicateRow, vecMulVec]
  rw [← h]
  exact det_one_add_replicateCol_mul_replicateRow u v

lemma det_one_add_scalar_projector {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (b : ℝ) :
    (1 + b • vecMulVec u u).det = 1 + b := by
  have h : b • vecMulVec u u = vecMulVec (b • u) u := by
    ext i j
    simp [vecMulVec, mul_assoc]
  rw [h, det_one_add_rank_one, dotProduct_smul, hu, smul_eq_mul, mul_one]

lemma tensor_factorization {u v : ι → ℝ} (huv : u ⬝ᵥ v = 0)
    {c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    tensor u v c q = c • ((1 + (c⁻¹-1) • vecMulVec u u) *
      (1 + (q-1) • vecMulVec v v)) := by
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, huv]
  simp only [zero_smul, vecMulVec_zero, smul_zero, add_zero]
  ext i j
  simp only [tensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Exact volume density before the volume-normalizing choice c=a²q^(-1/m).
No orientation choice appears in the determinant. -/
theorem tensor_det {u v : ι → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    {c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    (tensor u v c q).det = c ^ Fintype.card ι * c⁻¹ * q := by
  rw [tensor_factorization huv hc q, det_smul, det_mul,
    det_one_add_scalar_projector hu, det_one_add_scalar_projector hv]
  ring

lemma horizontalFactor_pos (m : ℕ) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    0 < horizontalFactor m a q :=
  mul_pos (sq_pos_of_pos ha) (Real.rpow_pos_of_pos hq _)

lemma horizontalFactor_normalization {m : ℕ} (hm : m ≠ 0)
    {a q : ℝ} (hq : 0 < q) :
    horizontalFactor m a q ^ m * q = a^(2*m) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [horizontalFactor, mul_pow, ← Real.rpow_mul_natCast hq.le]
  have he : (-1:ℝ)/(m:ℝ)*(m:ℝ) = -1 := div_mul_cancel₀ _ hm'
  rw [he, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one, ← pow_mul]

/-- The determinant and square-root volume density in dimension m+1 are
exact, including every intermediate orientation and both signs of pulses. -/
theorem normalized_tensor_det {m : ℕ} (hm : m ≠ 0)
    {u v : Fin (m+1) → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (tensor u v (horizontalFactor m a q) q).det = a^(2*m) := by
  rw [tensor_det hu hv huv (horizontalFactor_pos m ha hq).ne', Fintype.card_fin,
    pow_succ, mul_assoc _ _ (horizontalFactor m a q)⁻¹,
    mul_inv_cancel₀ (horizontalFactor_pos m ha hq).ne', mul_one]
  exact horizontalFactor_normalization hm hq

lemma normalized_tensor_density {m : ℕ} (hm : m ≠ 0)
    {u v : Fin (m+1) → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Real.sqrt (tensor u v (horizontalFactor m a q) q).det = a^m := by
  rw [normalized_tensor_det hm hu hv huv ha hq, mul_comm 2 m, pow_mul,
    Real.sqrt_sq (pow_nonneg ha.le _)]

end HarmonicCounterexample.Berger

end

noncomputable section
open Matrix Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Berger
lemma tensor_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι → ℝ}
    (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) (huv : u ⬝ᵥ v=0)
    {c q H : ℝ} (h1 : 1≤H) (hc : c≤H) (hcq : c*q≤H) (w : ι → ℝ) :
    w ⬝ᵥ (tensor u v c q *ᵥ w) ≤ H*(w ⬝ᵥ w) := by
  rw [tensor_quadratic]
  have hb := two_vector_bessel hu hv huv w
  have h₁ := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (u ⬝ᵥ w))
  have h₂ := mul_nonneg (sub_nonneg.2 hcq) (sq_nonneg (v ⬝ᵥ w))
  have h₃ := mul_nonneg (sub_nonneg.2 hc)
    (show 0 ≤ w ⬝ᵥ w-(u ⬝ᵥ w)^2-(v ⬝ᵥ w)^2 by linarith)
  nlinarith
end HarmonicCounterexample.Berger

end

noncomputable section
open Matrix Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Construction
open Cartesian Berger
lemma scale_uniform_bounds {μ : ℝ} (hμ : 0≤μ) {q : ℝ → ℝ}
    (hq : ∀ t,q t ∈ Set.Icc (1/2:ℝ) 2) :
    ∃ L H : ℝ,0<L ∧ 0<H ∧ ∀ t,
      L≤horizontalScale μ q t ∧ horizontalScale μ q t≤H := by
  let L : ℝ := (Real.exp (-μ*Scale.total))^2*(2:ℝ)^(-1/15:ℝ)
  let H : ℝ := (1/2:ℝ)^(-1/15:ℝ)
  have hL : 0<L := mul_pos (sq_pos_of_pos (Real.exp_pos _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hH : 0<H := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨L,H,hL,hH,fun t => ⟨?_,?_⟩⟩
  · apply mul_le_mul
    · exact pow_le_pow_left₀ (Real.exp_pos _).le (Scale.profile_lower hμ t) 2
    · exact Real.rpow_le_rpow_of_nonpos (by linarith [(hq t).1]) (hq t).2 (by norm_num)
    · exact (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).le
    · exact sq_nonneg _
  · calc
      horizontalScale μ q t ≤ 1*H := mul_le_mul
        (by nlinarith [Scale.profile_pos μ t,Scale.profile_le_one hμ t])
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (hq t).1 (by norm_num))
        (Real.rpow_nonneg (by linarith [(hq t).1]) _) (by norm_num)
      _ = H := one_mul _
end HarmonicCounterexample.Construction

end

noncomputable section
open Matrix Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Cartesian
open Berger
lemma squareRadius_le_norm {n : ℕ} (v : Space n) : squareRadius v ≤ n*‖v‖^2 := by
  calc
    squareRadius v = ∑ i : Fin n,(v i)^2 := by simp only [squareRadius,dotProduct,pow_two]
    _ ≤ ∑ i : Fin n,‖v‖^2 := Finset.sum_le_sum (fun i _ => by
      have hi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (v i)) (norm_nonneg v)).2 hi)
    _ = n*‖v‖^2 := by simp

lemma rawCoefficient_uniform_bounds {n : ℕ} (c q : ℝ → ℝ) (J : ℝ → ComplexStructure (Fin n))
    {L H : ℝ} (hL : 0<L) (hH : 0<H) (hc : ∀ t,L ≤ c t ∧ c t≤H)
    (hq : ∀ t,q t ∈ Set.Icc (1/2:ℝ) 2) :
    ∃ ell U : ℝ,0<ell ∧ 0<U ∧ ∀ x v : Space n,
      ell*‖v‖^2 ≤ v ⬝ᵥ (rawCoefficient c q J x *ᵥ v) ∧
      v ⬝ᵥ (rawCoefficient c q J x *ᵥ v) ≤ U*‖v‖^2 := by
  let ell := min 1 (L/2)
  let U := max 1 (2*H)
  have hell : 0<ell := lt_min (by norm_num) (by linarith)
  have hU : 0<U := lt_of_lt_of_le (by norm_num) (le_max_left 1 (2*H))
  refine ⟨ell,U*(n+1),hell,mul_pos hU (by positivity),fun x v => ?_⟩
  have hnorm : ‖v‖^2 ≤ squareRadius v := by
    have h := norm_le_radius v
    nlinarith [radius_sq v,radius_nonneg v,norm_nonneg v]
  have hpoint : ell*squareRadius v ≤ v ⬝ᵥ (rawCoefficient c q J x *ᵥ v) ∧
      v ⬝ᵥ (rawCoefficient c q J x *ᵥ v) ≤ U*squareRadius v := by
    by_cases hx : x=0
    · simp only [rawCoefficient,ite_eq_left hx,Matrix.one_mulVec]
      change ell*squareRadius v ≤ squareRadius v ∧ squareRadius v ≤ U*squareRadius v
      constructor
      · exact mul_le_of_le_one_left (squareRadius_nonneg v) (min_le_left _ _)
      · exact le_mul_of_one_le_left (squareRadius_nonneg v) (le_max_left _ _)
    · rw [rawCoefficient,ite_eq_right hx]
      have hcp : 0 ≤ c (logRadius x) := hL.le.trans (hc _).1
      constructor
      · apply tensor_lower_bound (radialUnit_unit hx) (hopfUnit_unit _ hx) (radial_hopf_orthogonal _ _) (min_le_left _ _)
        · exact (min_le_right _ _).trans (by linarith [(hc (logRadius x)).1])
        · exact (min_le_right _ _).trans (by nlinarith [(hc (logRadius x)).1,(hq (logRadius x)).1])
      · apply tensor_upper_bound (radialUnit_unit hx) (hopfUnit_unit _ hx) (radial_hopf_orthogonal _ _) (le_max_left _ _)
        · exact (hc _).2.trans ((by linarith : H≤2*H).trans (le_max_right _ _))
        · exact (mul_le_mul_of_nonneg_left (hq _).2 hcp).trans
            ((by linarith [(hc (logRadius x)).2] : c (logRadius x)*2≤2*H).trans (le_max_right _ _))
  refine ⟨(mul_le_mul_of_nonneg_left hnorm hell.le).trans hpoint.1,?_⟩
  calc
    _ ≤ U*squareRadius v := hpoint.2
    _ ≤ U*(n*‖v‖^2) := mul_le_mul_of_nonneg_left (squareRadius_le_norm v) hU.le
    _ ≤ U*(n+1)*‖v‖^2 := by nlinarith [sq_nonneg ‖v‖]
end HarmonicCounterexample.Cartesian

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Cartesian Berger Schedule AngularStream
open scoped Topology ContDiff

lemma rawCoefficient_density {μ : ℝ} {q : ℝ → ℝ} (hqp : ∀ t,0<q t)
    (J : ℝ → ComplexStructure (Fin 16)) (x : Space 16) (hx : x≠0) :
    Real.sqrt (rawCoefficient (horizontalScale μ q) q J x).det=
      (Scale.profile μ (logRadius x))^15 := by
  rw [rawCoefficient,ite_eq_right hx]
  exact normalized_tensor_density (m:=15) (by norm_num) (radialUnit_unit hx)
    (hopfUnit_unit _ hx) (radial_hopf_orthogonal _ _) (Scale.profile_pos μ _) (hqp _)

/-- Completeness, exact radial distance and positive subunit AVR for the actual
Cartesian tensor, with no ellipticity or volume conclusion left as a hypothesis. -/
theorem profile_metric_global {μ : ℝ} (hμ : 0≤μ)
    {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hqb : ∀ t,q t ∈ Icc (1/2:ℝ) 2)
    (J : ℝ → ComplexStructure (Fin 16))
    (hJ : ∀ t,(∀ᶠ u in 𝓝 t,J u=J t) ∨ (∀ᶠ u in 𝓝 t,q u=1))
    (hc0 : ∀ t≤0,horizontalScale μ q t=1) (hq0 : ∀ t≤0,q t=1)
    (ha : Tendsto (Scale.profile μ) atTop (𝓝 a)) :
    let hqp : ∀ t,0<q t := fun t => lt_of_lt_of_le (by norm_num) (hqb t).1
    let g := bergerMetric (horizontalScale μ q) q J (horizontalScale_smooth hq hqp μ)
      hq (horizontalScale_pos hqp μ) hqp hJ hc0 hq0
    Complete g ∧ EuclideanNearOrigin g ∧ PositiveSubunitAVR g ∧
      ∀ x,distance g 0 x=radius x := by
  dsimp only
  let hqp : ∀ t,0<q t := fun t => lt_of_lt_of_le (by norm_num) (hqb t).1
  let g := bergerMetric (horizontalScale μ q) q J (horizontalScale_smooth hq hqp μ)
      hq (horizontalScale_pos hqp μ) hqp hJ hc0 hq0
  have he : EuclideanNearOrigin g := bergerMetric_euclidean _ _ _ _ _ _ _ _ _ _
  have hd : ∀ x,distance g 0 x=radius x := distance_origin_eq_radius g
    (rawCoefficient_radial _ _ _) (by simp [g,bergerMetric,rawCoefficient])
  have hc : Complete g := by
    obtain ⟨L,H,hL,hH,hb⟩ := scale_uniform_bounds hμ hqb
    obtain ⟨ell,U,hell,hU,h⟩ := rawCoefficient_uniform_bounds _ q J hL hH hb hqb
    apply complete_of_uniform_bounds g (Real.sqrt_pos.2 hell) (Real.sqrt_pos.2 hU)
    · intro x v
      rw [Real.sq_sqrt hell.le,quadratic_eq_dot]
      exact (h x v).1
    · intro x v
      rw [Real.sq_sqrt hU.le,quadratic_eq_dot]
      exact (h x v).2
  refine ⟨hc,he,?_,hd⟩
  apply metric_avr_of_density (C:=1) (by norm_num : 0<16) g hd
    (pow_pos a_pos 15) (pow_lt_one₀ a_pos.le a_lt_one (by norm_num : 15≠0))
  · intro x
    by_cases hx : x=0
    · subst x;simp [g,bergerMetric,rawCoefficient]
    · change Real.sqrt (rawCoefficient (horizontalScale μ q) q J x).det ≤ (1:ℝ)
      rw [rawCoefficient_density hqp J x hx]
      exact pow_le_one₀ (Scale.profile_pos μ _).le (Scale.profile_le_one hμ _)
  · intro x hx
    apply ((profile_scaling_limit ha hx).pow 15).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (rawCoefficient_density hqp J (R • x) (smul_ne_zero hR.ne' hx)).symm

end HarmonicCounterexample.Construction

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

namespace HarmonicCounterexample
open Matrix Berger Cartesian
variable {n : ℕ}

lemma laplace_congr (g : SmoothMetric n) {f h : Space n → ℝ} {x : Space n}
    (he : f =ᶠ[𝓝 x] h) : laplaceBeltrami g f x = laplaceBeltrami g h x := by
  have hd (i j : Fin n) : coordDeriv i (coordDeriv j f) x = coordDeriv i (coordDeriv j h) x :=
    coordDeriv_congr (he.eventually_nhds.mono fun _ hy => coordDeriv_congr hy j) i
  simp only [laplaceBeltrami,coordDeriv_congr he,hd]

lemma laplace_eq_euclidean_of_flat (g : SmoothMetric n) {x : Space n}
    (hg : ∀ᶠ y in 𝓝 x, g.coeff y = 1) (f : Space n → ℝ) :
    laplaceBeltrami g f x = euclideanLaplacian f x := by
  have hd (k i j : Fin n) : coordDeriv k (fun y => g.coeff y i j) x = 0 := by
    rw [coordDeriv_congr (hg.mono fun _ hy => congrFun (congrFun hy i) j) k]
    exact coordDeriv_const _ _ _
  have hΓ (k i j : Fin n) : christoffel g x k i j = 0 := by simp [christoffel,hd]
  simp [laplaceBeltrami,hΓ,hg.self_of_nhds,Matrix.one_apply,euclideanLaplacian,hessian,
    Matrix.trace,Matrix.diag]

end HarmonicCounterexample

end

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Cartesian
open Matrix Berger
variable {n : ℕ} {ι : Type*} [Fintype ι]

lemma synthesized_harmonic_at_ne_zero (g : SmoothMetric n) (J : ComplexStructure (Fin n))
    {l : ℝ} {P : ι → Space n → ℝ} {Y Y1 Y2 : ℝ → ι → ℝ}
    (hY : ∀ t i, HasDerivAt (fun s => Y s i) (Y1 t i) t)
    (hY1 : ∀ t i, HasDerivAt (fun s => Y1 s i) (Y2 t i) t)
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hE : ∀ i x, euler (P i) x = l*P i x)
    (hH : ∀ i x, euclideanLaplacian (P i) x = 0) {x : Space n} (hx : x ≠ 0)
    {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0) (u v : ℝ)
    (hg : (g.coeff x)⁻¹ = polarTensor J x A⁻¹ (A*q)⁻¹)
    (hΓ : ∀ k i j, christoffel g x k i j = normalizedConnectionCoeff J x A q u v k i j)
    (H : Matrix ι ι ℝ)
    (hW : ∀ i, hopfDerivative J (hopfDerivative J (P i)) x = ∑ j, H i j*P j x)
    (hODE : ∀ i, Y2 (logRadius x) i+((n:ℝ)-2+((n:ℝ)-1)*u+v)*Y1 (logRadius x) i =
      A⁻¹*l*(l+(n:ℝ)-2)*Y (logRadius x) i-
      ((A*q)⁻¹-A⁻¹)*∑ j, H j i*Y (logRadius x) j) :
    laplaceBeltrami g (synthesized l P Y) x = 0 := by
  have hdiff (i : ι) {y : Space n} (hy : y ≠ 0) :
      DifferentiableAt ℝ (fun y => regularCoefficient l Y i (logRadius y)*P i y) y :=
    (logProfile_differentiableAt (fun t => regularCoefficient_deriv (hY t) i) hy).mul
      ((hP i).differentiable (by simp) y)
  have hnd (i : ι) : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (fun y => regularCoefficient l Y i (logRadius y)*P i y) y :=
    (eventually_ne_nhds hx).mono fun _ hy => hdiff i hy
  have hdd (i : ι) (j : Fin n) : DifferentiableAt ℝ
      (coordDeriv j (fun y => regularCoefficient l Y i (logRadius y)*P i y)) x := by
    exact coordDeriv_product_differentiableAt
      ((eventually_ne_nhds hx).mono fun _ hy =>
        logProfile_differentiableAt (fun t => regularCoefficient_deriv (hY t) i) hy)
      (Filter.Eventually.of_forall ((hP i).differentiable (by simp)))
      (logProfile_coord_differentiableAt (fun t => regularCoefficient_deriv (hY t) i)
        (fun t => regularCoefficient_second (hY t) (hY1 t) i) hx)
      (fun j => (coordDeriv_smooth (hP i) j).differentiable (by simp) x) j
  apply (mul_eq_zero.mp ?_).resolve_left (squareRadius_pos hx).ne'
  change (x ⬝ᵥ x)*laplaceBeltrami g (synthesized l P Y) x = 0
  unfold synthesized
  rw [laplace_sum g hnd hdd,Finset.mul_sum]
  simp only [laplace_regular_term g J hY hY1 (hP _) (hE _) (hH _) hx hA hq u v hg hΓ,
    hODE,hW]
  let d := ((A*q)⁻¹-A⁻¹)
  have he (j : ι) :
      (A⁻¹*l*(l+(n:ℝ)-2)*Y (logRadius x) j-d*(∑ i,H i j*Y (logRadius x) i)-
      A⁻¹*l*(l+(n:ℝ)-2)*Y (logRadius x) j)*P j x+
      d*Y (logRadius x) j*(∑ i,H j i*P i x) =
      d*((∑ i,Y (logRadius x) j*H j i*P i x)-
        ∑ i,Y (logRadius x) i*H i j*P j x) := by
    have h1 : (∑ i,H i j*Y (logRadius x) i)*P j x =
        ∑ i,Y (logRadius x) i*H i j*P j x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h2 : Y (logRadius x) j*(∑ i,H j i*P i x) =
        ∑ i,Y (logRadius x) j*H j i*P i x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      _ = d*(Y (logRadius x) j*(∑ i,H j i*P i x)-
        (∑ i,H i j*Y (logRadius x) i)*P j x) := by ring
      _ = _ := by rw [h1,h2]
  simp only [← show d = ((A*q)⁻¹-A⁻¹) from rfl,he,← Finset.mul_sum,
    Finset.sum_sub_distrib]
  have hs : (∑ j,∑ i,Y (logRadius x) j*H j i*P i x) =
      ∑ j,∑ i,Y (logRadius x) i*H i j*P j x := Finset.sum_comm
  rw [hs,sub_self,mul_zero,mul_zero]

end HarmonicCounterexample.Cartesian

end

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger Cartesian
variable {n : ℕ}

lemma evaluate_smooth (P : PolynomialSpace n) : ContDiff ℝ ∞ (evaluate P) := by
  unfold evaluate
  induction P using MvPolynomial.induction_on with
  | C c => simpa [Angular.evaluate] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => c))
  | add P Q hp hq => simpa only [Angular.evaluate, eval_add] using hp.add hq
  | mul_X P i hp => simpa only [Angular.evaluate, eval_mul, eval_X] using hp.mul (contDiff_apply ℝ ℝ i)

lemma coordDeriv_evaluate (P : PolynomialSpace n) (i : Fin n) :
    coordDeriv i (evaluate P) = evaluate (pderiv i P) := by
  ext x
  unfold evaluate
  induction P using MvPolynomial.induction_on with
  | C c => simp [coordDeriv_const]
  | add P Q hp hq =>
    simp only [eval_add]
    change coordDeriv i (fun y => eval y P+eval y Q) x = _
    rw [coordDeriv_add ((evaluate_smooth P).differentiable (by simp) x)
      ((evaluate_smooth Q).differentiable (by simp) x),hp,hq]
    simp
  | mul_X P j hp =>
    simp only [eval_mul,eval_X]
    change coordDeriv i (fun y => eval y P*y j) x = _
    rw [coordDeriv_mul ((evaluate_smooth P).differentiable (by simp) x)
      (hasFDerivAt_apply j x).differentiableAt,hp,coordDeriv_coordinate]
    simp only [Angular.evaluate,pderiv_mul,pderiv_X,eval_add,eval_mul,eval_X]
    by_cases h : i = j
    · subst j; simp [add_comm,mul_comm]
    · simp [Ne.symm h,mul_comm]

lemma euler_evaluate {P : PolynomialSpace n} {l : ℕ} (hP : P.IsHomogeneous l) (x : Space n) :
    euler (evaluate P) x = (l : ℝ)*evaluate P x := by
  have h := congrArg (eval x) hP.sum_X_mul_pderiv
  simpa only [map_sum,eval_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast,
    euler,Berger.gradient,dotProduct,coordDeriv_evaluate,Angular.evaluate] using h

lemma euclideanLaplacian_evaluate (P : PolynomialSpace n) (x : Space n) :
    euclideanLaplacian (evaluate P) x = evaluate (polynomialLaplacian P) x := by
  simp [euclideanLaplacian,hessian,Matrix.trace,Matrix.diag,coordDeriv_evaluate,Angular.evaluate,
    polynomialLaplacian]

lemma harmonicPolynomials_euler {l : ℕ} (P : harmonicPolynomials n l) (x : Space n) :
    euler (evaluate (P : PolynomialSpace n)) x = (l:ℝ)*evaluate (P : PolynomialSpace n) x :=
  euler_evaluate P.property.1 x

lemma harmonicPolynomials_harmonic {l : ℕ} (P : harmonicPolynomials n l) (x : Space n) :
    euclideanLaplacian (evaluate (P : PolynomialSpace n)) x = 0 := by
  rw [euclideanLaplacian_evaluate,show polynomialLaplacian (P : PolynomialSpace n) = 0 from P.property.2]
  simp [Angular.evaluate]

end HarmonicCounterexample.Angular

end

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger Cartesian
variable {n : ℕ}

lemma evaluate_homogeneous {P : PolynomialSpace n} {l : ℕ} (hP : P.IsHomogeneous l)
    (c : ℝ) (x : Space n) : evaluate P (c • x) = c^l*evaluate P x := by
  unfold evaluate
  conv_lhs => rw [P.as_sum]
  conv_rhs => arg 2; rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : Finsupp.degree d = l := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.1 hd)
  simp only [eval_monomial,Finsupp.prod,Pi.smul_apply,smul_eq_mul,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,hdeg]
  ring

lemma evaluate_sum {ι : Type*} (s : Finset ι) (P : ι → PolynomialSpace n) (x : Space n) :
    evaluate (∑ i ∈ s,P i) x = ∑ i ∈ s,evaluate (P i) x := by simp [Angular.evaluate]

lemma evaluate_smul (c : ℝ) (P : PolynomialSpace n) (x : Space n) :
    evaluate (c • P) x = c*evaluate P x := by simp [Angular.evaluate]

end HarmonicCounterexample.Angular

end

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger Cartesian
variable {n : ℕ}
lemma hopf_evaluate (J : ComplexStructure (Fin n)) (P : PolynomialSpace n) (x : Space n) :
    hopfDerivative J (evaluate P) x = evaluate (polynomialRotation J.matrix P) x := by
  simp only [hopfDerivative,Berger.gradient,dotProduct,Matrix.mulVec,coordDeriv_evaluate,
    polynomialRotation_apply,evaluate_sum,evaluate_smul,Angular.evaluate,eval_mul,eval_X,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HarmonicCounterexample.Angular

end

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger Cartesian
variable {n : ℕ}

lemma evaluate_zero_of_core {P : PolynomialSpace n}
    (hP : ∀ x, squareRadius x < 1 → evaluate P x = 0) : P = 0 := by
  let d : ℝ := 1/((n:ℝ)+1)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < d := by positivity
  have hnd : (n:ℝ)*d^2 < 1 := by
    dsimp [d]
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_one (sq_pos_of_pos (by positivity))]
    nlinarith [sq_nonneg (n:ℝ)]
  apply MvPolynomial.funext_set (fun _ => Set.Ioo (-d) d)
    (fun _ => Set.Ioo_infinite (by linarith))
  intro x hx
  rw [map_zero]
  apply hP
  have hi (i : Fin n) : x i*x i ≤ d^2 := by
    have hh := hx i (Set.mem_univ i)
    nlinarith [hh.1,hh.2]
  have hs : squareRadius x ≤ (n:ℝ)*d^2 := by
    unfold squareRadius dotProduct
    calc
      _ ≤ ∑ i : Fin n,d^2 := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp
  linarith

/-- Equality on the flat core determines the actual polynomial, not merely its
restriction to a formal angular vector space. -/
lemma evaluate_eq_of_core {P Q : PolynomialSpace n}
    (h : ∀ x, squareRadius x < 1 → evaluate P x = evaluate Q x) : P = Q := by
  apply sub_eq_zero.mp
  apply evaluate_zero_of_core
  intro x hx
  simp only [Angular.evaluate,eval_sub,h x hx,sub_self]

lemma rotation_evaluate (J : ComplexStructure (Fin n)) (l : ℕ)
    (P : harmonicPolynomials n l) (x : Space n) :
    hopfDerivative J (evaluate (P : PolynomialSpace n)) x =
      evaluate ((rotation J l P) : PolynomialSpace n) x := hopf_evaluate J P x

end HarmonicCounterexample.Angular

end

noncomputable section
open Filter
open scoped BigOperators Topology ContDiff

namespace HarmonicCounterexample.Cartesian
open Matrix Berger Angular MvPolynomial
variable {n : ℕ} {ι : Type*} [Fintype ι]

lemma synthesized_core_eq {l : ℝ} {P : ι → PolynomialSpace n} {Y : ℝ → ι → ℝ}
    {c : ι → ℝ} (hc : ∀ t ≤ 0, Y t = Real.exp (l*t) • c) {x : Space n}
    (hx : squareRadius x < 1) :
    synthesized l (fun i => evaluate (P i)) Y x = evaluate (∑ i,c i • P i) x := by
  have ht : logRadius x ≤ 0 := by
    unfold logRadius
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (Real.log_nonpos (squareRadius_nonneg x) hx.le)
  simp only [synthesized,regularCoefficient_core hc ht,evaluate_sum,evaluate_smul]

lemma synthesized_harmonic_at_zero (g : SmoothMetric n)
    (hg : ∀ᶠ x in 𝓝 0, g.coeff x = 1) {l : ℕ}
    (P : ι → harmonicPolynomials n l) {Y : ℝ → ι → ℝ} {c : ι → ℝ}
    (hc : ∀ t ≤ 0, Y t = Real.exp ((l:ℝ)*t) • c) :
    laplaceBeltrami g (synthesized l (fun i => evaluate (P i : PolynomialSpace n)) Y) 0 = 0 := by
  have he : synthesized l (fun i => evaluate (P i : PolynomialSpace n)) Y =ᶠ[𝓝 0]
      evaluate (∑ i,c i • (P i : PolynomialSpace n)) := by
    have hr : ∀ᶠ x : Space n in 𝓝 0,squareRadius x < 1 :=
      squareRadius_smooth.continuous.continuousAt.eventually (eventually_lt_nhds (by simp))
    exact hr.mono fun _ hx => synthesized_core_eq hc hx
  rw [laplace_congr g he,laplace_eq_euclidean_of_flat g hg,euclideanLaplacian_evaluate]
  have hh : polynomialLaplacian (∑ i,c i • (P i : PolynomialSpace n)) = 0 := by
    simp only [map_sum,map_smul,show ∀ i, polynomialLaplacian (P i : PolynomialSpace n) = 0 from
      fun i => (P i).property.2,smul_zero,Finset.sum_const_zero]
  simp only [hh,Angular.evaluate,map_zero]

end HarmonicCounterexample.Cartesian

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger
open scoped ContDiff Topology InnerProductSpace
variable {n : ℕ}

lemma angularOperator_round (J : ComplexStructure (Fin n)) (l : ℕ) (c : ℝ) :
    angularOperator J l c 1 = (c⁻¹*roundEigenvalue n l) • 1 := by
  ext P
  simp only [angularOperator,inv_one,sub_self,_root_.smul_apply,_root_.add_apply,
    one_apply_eq_self,_root_.zero_smul,_root_.add_zero,_root_.smul_smul]

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open Module MvPolynomial Matrix Berger Cartesian
open scoped ContDiff
variable {n l : ℕ} {ι : Type*} [Fintype ι]

lemma coordinates_sum (b : Basis ι ℝ (harmonicPolynomials n l))
    (P : harmonicPolynomials n l) : ∑ i, coordinates b P i • b i = P := b.sum_equivFun P

lemma basis_evaluate (b : Basis ι ℝ (harmonicPolynomials n l))
    (P : harmonicPolynomials n l) (x : Space n) :
    (∑ i, coordinates b P i*evaluate (b i : PolynomialSpace n) x) =
      evaluate (P : PolynomialSpace n) x := by
  have h := congrArg (fun Q : harmonicPolynomials n l => evaluate (Q : PolynomialSpace n) x)
    (coordinates_sum b P)
  simpa only [Submodule.coe_sum, Submodule.coe_smul,evaluate_sum,evaluate_smul] using h

lemma basis_operator_coordinates (b : Basis ι ℝ (harmonicPolynomials n l))
    (T : harmonicPolynomials n l →L[ℝ] harmonicPolynomials n l)
    (P : harmonicPolynomials n l) (i : ι) :
    coordinates b (T P) i = ∑ j,coordinates b (T (b j)) i*coordinates b P j := by
  have h := congrArg (fun Q => coordinates b (T Q) i) (coordinates_sum b P)
  rw [← h]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma square_rotation_basis_evaluate (b : Basis ι ℝ (harmonicPolynomials n l))
    (J : ComplexStructure (Fin n)) (i : ι) (x : Space n) :
    hopfDerivative J (hopfDerivative J (evaluate (b i : PolynomialSpace n))) x =
      ∑ j,coordinates b ((rotationCLM J l*rotationCLM J l) (b i)) j*
        evaluate (b j : PolynomialSpace n) x := by
  rw [basis_evaluate]
  have he (P : harmonicPolynomials n l) :
      hopfDerivative J (evaluate (P : PolynomialSpace n)) =
        evaluate (rotationCLM J l P : PolynomialSpace n) := funext (rotation_evaluate J l P)
  rw [he,he]
  rfl

lemma angularOperator_basis_coordinates (b : Basis ι ℝ (harmonicPolynomials n l))
    (J : ComplexStructure (Fin n)) (c q : ℝ) (P : harmonicPolynomials n l) (i : ι) :
    coordinates b (angularOperator J l c q P) i =
      c⁻¹*roundEigenvalue n l*coordinates b P i +
      c⁻¹*(1-q⁻¹)*(∑ j,coordinates b ((rotationCLM J l*rotationCLM J l) (b j)) i*
        coordinates b P j) := by
  change coordinates b (c⁻¹ • (roundEigenvalue n l • P +
    (1-q⁻¹) • ((rotationCLM J l*rotationCLM J l) P))) i = _
  simp only [map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [basis_operator_coordinates b (rotationCLM J l*rotationCLM J l) P i]
  ring

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule AngularStream LinearODE Berger Cartesian Pulses
open FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace

variable (L:ℕ) [NeZero L]

variable {L} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
omit [NeZero L]
variable (F:Stream L target)

lemma geometry_main : Complete F.metric ∧ EuclideanNearOrigin F.metric ∧
    PositiveSubunitAVR F.metric ∧ ∀x,distance F.metric 0 x=radius x :=
  profile_metric_global mu_pos.le F.q_smooth F.qbounds F.J F.J_local
    F.c_center F.q_center profile_limit

lemma ricci : RicciNonnegative F.metric := by
  apply bergerMetric_ricciNonnegative F.c F.q (horizontalSlope mu F.q) (logSlope F.q)
    F.J F.c_smooth F.q_smooth F.c_pos F.q_pos F.J_local F.c_center F.q_center
  · exact horizontalScale_hasDeriv (F.q_smooth.differentiable (by simp)) F.q_pos mu
  · exact logSlope_hasDeriv (F.q_smooth.differentiable (by simp)) F.q_pos
  · exact (horizontalSlope_smooth F.q_smooth F.q_pos mu).differentiable (by simp)
  · exact (logSlope_smooth F.q_smooth F.q_pos).differentiable (by simp)
  · intro t;exact (F.curvature t).1
  · intro t;exact (F.curvature t).2.1
  · intro t;exact (F.curvature t).2.2

lemma drift_eq (t:ℝ) : drift t=14+15*horizontalSlope mu F.q t+logSlope F.q t := by
  unfold drift horizontalSlope;ring

lemma coefficient_eq (l:Fin L) (t:ℝ) :
    (geometry L).coefficient F.word.slot F.s F.j0 l t=
      Angular.angularOperator (F.J t) (l.val+2) (F.c t) (F.q t) := by
  rw [HistoryGeometry.coefficient,angular_globalSlot _ _ _ _ F.d F.selects]
  have hD : ((globalSlot F.d F.j0 t).elim ((geometry L).D₀ l)
      (fun i=>(system L).D l (F.word.slot i)))=
      Angular.rotationCLM (F.J t) (l.val+2)*Angular.rotationCLM (F.J t) (l.val+2) := by
    cases h : globalSlot F.d F.j0 t <;>
      simp only [J,h,Option.elim,system,geometry,Dround,D,Jround]
  rw [hD]
  have hB : (system L).B l=Angular.roundEigenvalue 16 (l.val+2) := by
    simp only [system,B,degree,Angular.roundEigenvalue,Nat.cast_add,Nat.cast_ofNat] <;> ring
  change alpha t • PulseTaylor.angular (1/15) ((system L).B l • 1)
    (Angular.rotationCLM (F.J t) (l.val+2)*Angular.rotationCLM (F.J t) (l.val+2)) (F.q t)=_
  rw [hB]
  have hc : (F.c t)⁻¹=alpha t*(F.q t)^(1/15:ℝ) := by
    rw [c,horizontalScale,_root_.mul_inv_rev,show (-1:ℝ)/15=-(1/15) by ring,Real.rpow_neg (F.q_pos t).le]
    simp only [inv_inv,alpha] <;> ring
  have hr : (F.q t)^(1/15:ℝ)-(F.q t)^((1/15:ℝ)-1)=
      (F.q t)^(1/15:ℝ)*(1-(F.q t)⁻¹) := by
    rw [Real.rpow_sub_one (F.q_pos t).ne'];ring
  rw [PulseTaylor.angular,Angular.angularOperator,hc,hr]
  module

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
open MeasureTheory
open scoped InnerProductSpace

namespace HarmonicCounterexample.LinearODE
open Set

/-- The logarithm of the ACTUAL positive scalar value is the integral of its
actual baseline. This is the bridge from Riccati estimates to diagonal growth. -/
lemma actual_scalar_log_value {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ T : ℝ}
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) :
    Real.log (scalarPhase A p 1 θ T).1=∫ t in (0:ℝ)..T,scalarBaseline A p θ t := by
  have hn (t : ℝ) (ht : 0 ≤ t) : (scalarPhase A p 1 θ t).1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (actual_scalar_baseline_positive hA hp hMA hMp hAn hpn hAp hθ ht).1)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => Real.log (scalarPhase A p 1 θ s).1) (scalarBaseline A p θ t) t := by
    exact (scalarPhase_value_deriv hA hp hMA hMp hAn hpn 1 θ t).log (hn t ht.1)
  have hc : ContinuousOn (scalarBaseline A p θ) (Icc 0 T) := fun t ht =>
    (actual_scalar_baseline_deriv hA hp hMA hMp hAn hpn hAp hθ ht.1).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le hT] using ht))
    (hc.intervalIntegrable_of_Icc hT)
  simpa only [scalarPhase_init,Real.log_one,sub_zero] using hh.symm

end HarmonicCounterexample.LinearODE

end

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace HarmonicCounterexample.LinearODE
open Set
/-- Integrated damping with the actual time-dependent forcing. Rise/fall
costs need not be artificially small; only their relative duration matters. -/
theorem actual_scalar_variable_integrated {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ d γ T : ℝ}
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hpl : ∀ t ∈ Icc 0 T,γ ≤ p t) :
    (∫ t in (0:ℝ)..T,|scalarBaseline A p θ t-d|) ≤
      (|θ-d|+∫ t in (0:ℝ)..T,|A t-p t*d-d^2|)/γ := by
  let v := scalarBaseline A p θ
  let r := fun t => |A t-p t*d-d^2|
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => v s-d) ((A t-p t*d-d^2)-(p t+v t+d)*(v t-d)) t := by
    apply ((actual_scalar_baseline_deriv hA hp hMA hMp hAn hpn hAp hθ ht.1).sub_const d).congr_deriv
    dsimp only [v] <;> ring
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      ⟪v t-d,(A t-p t*d-d^2)-(p t+v t+d)*(v t-d)⟫_ℝ ≤
        -γ*‖v t-d‖^2+r t*‖v t-d‖ := by
    have hv := (actual_scalar_baseline_positive hA hp hMA hMp hAn hpn hAp hθ ht.1).2
    change 0 ≤ v t at hv
    have hc : γ ≤ p t+v t+d := by linarith [hpl t ht]
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (v t-d))
    have hf : (v t-d)*(A t-p t*d-d^2) ≤ r t*|v t-d| := by
      calc
        _ ≤ |(v t-d)*(A t-p t*d-d^2)| := le_abs_self _
        _ = _ := by rw [abs_mul];exact mul_comm _ _
    simp only [RCLike.inner_apply,conj_trivial,Real.norm_eq_abs,sq_abs]
    nlinarith
  have hz (t : ℝ) (_ : t ∈ Icc 0 T) (h : v t-d=0) :
      ‖(A t-p t*d-d^2)-(p t+v t+d)*(v t-d)‖ ≤ r t := by
    simp only [h,mul_zero,sub_zero,Real.norm_eq_abs,r,le_refl]
  have hr : Continuous r := ((hA.sub (hp.mul continuous_const)).sub continuous_const).abs
  have hh := dissipative_integral_on hT hder hr.continuousOn he hz
  simp only [Real.norm_eq_abs,v,scalarBaseline_init] at hh
  apply (le_div_iff₀ hγ).2
  nlinarith [abs_nonneg (scalarBaseline A p θ T-d)]

/-- Finite complete-leg logarithmic error, with its exact forcing integral. -/
theorem actual_scalar_variable_growth {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ d γ T : ℝ}
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hpl : ∀ t ∈ Icc 0 T,γ ≤ p t) :
    |Real.log (scalarU A p T+θ*scalarV A p T)-d*T| ≤
      (|θ-d|+∫ t in (0:ℝ)..T,|A t-p t*d-d^2|)/γ := by
  have hy := scalarPhase_linear hA hp hMA hMp hAn hpn 1 θ T
  simp only [one_mul] at hy
  rw [←hy,actual_scalar_log_value hA hp hMA hMp hAn hpn hAp hθ hT]
  have hc : ContinuousOn (scalarBaseline A p θ) (Icc 0 T) := fun t ht =>
    (actual_scalar_baseline_deriv hA hp hMA hMp hAn hpn hAp hθ ht.1).continuousAt.continuousWithinAt
  have he : (∫ t in (0:ℝ)..T,scalarBaseline A p θ t)-d*T=
      ∫ t in (0:ℝ)..T,scalarBaseline A p θ t-d := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hT) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm d T]
  rw [he]
  have hh := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun t => scalarBaseline A p θ t-d) hT
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans (actual_scalar_variable_integrated hA hp hMA hMp hAn hpn hAp hθ hd hγ hT hpl)
end HarmonicCounterexample.LinearODE

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HarmonicCounterexample.LinearODE
/-- Complete-leg forcing estimate. The two short transition/rest pieces cost
only their true total duration; the long dwell uses its separate small bound. -/
lemma integral_three_piece_bound {f : ℝ → ℝ} (hf : Continuous f)
    {T L C ε : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hbound : ∀ t ∈ Icc 0 (3*T+L),f t ≤ C)
    (hsmall : ∀ t ∈ Icc T (T+L),f t ≤ ε) :
    (∫ t in (0:ℝ)..3*T+L,f t) ≤ 3*C*T+ε*L := by
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) hT (hf.intervalIntegrable 0 T) intervalIntegrable_const
    (fun t ht => hbound t ⟨ht.1,by linarith [ht.2]⟩)
  have h2 := intervalIntegral.integral_mono_on (μ:=volume) (show T ≤ T+L by linarith)
    (hf.intervalIntegrable T (T+L)) intervalIntegrable_const hsmall
  have h3 := intervalIntegral.integral_mono_on (μ:=volume) (show T+L ≤ 3*T+L by linarith)
    (hf.intervalIntegrable (T+L) (3*T+L)) intervalIntegrable_const
    (fun t ht => hbound t ⟨by linarith [ht.1],ht.2⟩)
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable 0 T)
    (hf.intervalIntegrable T (T+L))
  have he' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable 0 (T+L))
    (hf.intervalIntegrable (T+L) (3*T+L))
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h1 h2 h3
  linarith

/-- True scalar U+theta V has the dwell-normalized root exponent whenever
only the DWELL forcing tends to zero and the actual transition fraction does.
No uniform smallness on the short rise/fall/rest portions is asserted. -/
theorem scalar_complete_leg_limit (A p : ℕ → ℝ → ℝ) (T L : ℕ → ℝ)
    {θ d γ MA Mp C : ℝ}
    (hA : ∀ j,Continuous (A j)) (hp : ∀ j,Continuous (p j))
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ j t,|A j t| ≤ MA) (hpn : ∀ j t,|p j t| ≤ Mp)
    (hAp : ∀ j t,0 ≤ t → 0 ≤ A j t)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hT : ∀ j,0 ≤ T j) (hL : ∀ j,0 < L j)
    (hLtop : Tendsto L atTop atTop)
    (hratio : Tendsto (fun j => T j/L j) atTop (𝓝 0))
    (hpl : ∀ᶠ j in atTop,∀ t ∈ Icc 0 (3*T j+L j),γ ≤ p j t)
    (hbound : ∀ j,∀ t ∈ Icc 0 (3*T j+L j),|A j t-p j t*d-d^2| ≤ C)
    (hsmall : ∀ ε>0,∀ᶠ j in atTop,∀ t ∈ Icc (T j) (T j+L j),|A j t-p j t*d-d^2| ≤ ε) :
    Tendsto (fun j => Real.log (scalarU (A j) (p j) (3*T j+L j)+
      θ*scalarV (A j) (p j) (3*T j+L j))/L j) atTop (𝓝 d) := by
  have hInv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hLtop
  have hrem : Tendsto (fun j => |θ-d|/(γ*L j)+(3*C/γ+3*d)*(T j/L j)) atTop (𝓝 0) := by
    have hh := ((hInv.const_mul (|θ-d|/γ)).add (hratio.const_mul (3*C/γ+3*d)))
    simp only [mul_zero,add_zero] at hh
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ext j;ring
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hs := hsmall (ε*γ/2) (by positivity)
  have he := hrem.eventually (eventually_lt_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hpl.and (hs.and he))
  refine ⟨N,fun j hj => ?_⟩
  obtain ⟨hjpl,hjs,hjr⟩ := hN j hj
  have hlen : 0 ≤ 3*T j+L j := by linarith [hT j,hL j]
  have hh := actual_scalar_variable_growth (hA j) (hp j) hMA hMp
    (hAn j) (hpn j) (hAp j) hθ hd hγ hlen hjpl
  have hi := integral_three_piece_bound
    (((hA j).sub ((hp j).mul continuous_const)).sub continuous_const).abs
    (hT j) (hL j).le (hbound j) hjs
  let v := Real.log (scalarU (A j) (p j) (3*T j+L j)+θ*scalarV (A j) (p j) (3*T j+L j))
  change |v-d*(3*T j+L j)| ≤ _ at hh
  have hhh : |v-d*(3*T j+L j)| ≤ (|θ-d|+(3*C*T j+(ε*γ/2)*L j))/γ :=
    hh.trans (div_le_div_of_nonneg_right (add_le_add_right hi |θ-d|) hγ.le)
  have hv : |v-d*L j| ≤ |v-d*(3*T j+L j)|+3*d*T j := by
    have heq : v-d*L j=(v-d*(3*T j+L j))+3*d*T j := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (by exact mul_nonneg (mul_nonneg (by norm_num) hd) (hT j) : 0 ≤ 3*d*T j)])
  rw [Real.dist_eq]
  change |v/L j-d| < ε
  have heq : |v/L j-d|=|v-d*L j|/L j := by
    calc
      _ = |(v-d*L j)/L j| := congrArg abs (by field_simp [ne_of_gt (hL j)])
      _ = _ := by rw [abs_div,abs_of_pos (hL j)]
  rw [heq]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hv.trans (add_le_add_left hhh _)) (hL j).le)
  have heq' : ((|θ-d|+(3*C*T j+(ε*γ/2)*L j))/γ+3*d*T j)/L j=
      (|θ-d|/(γ*L j)+(3*C/γ+3*d)*(T j/L j))+ε/2 := by
    field_simp [ne_of_gt hγ,ne_of_gt (hL j)] <;> ring
  rw [heq'];linarith
end HarmonicCounterexample.LinearODE

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HarmonicCounterexample.Schedule
lemma dwell_atTop_limit : Tendsto dwell atTop atTop := by
  exact (tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp
    (tendsto_atTop_mono (fun j : ℕ => show (j:ℝ) ≤ (j:ℝ)+1 by linarith)
      tendsto_natCast_atTop_atTop)
lemma pulse_dwell_limit : Tendsto (fun j => pulse j/dwell j) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun j : ℕ => show (j:ℝ) ≤ (j:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext j
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  dsimp [pulse,dwell]
  field_simp
end HarmonicCounterexample.Schedule

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.legLambda_dwell (d₀ : ∀ b,ι b → ℝ) {j0 j : ℕ} (hj : j0 ≤ j)
    (b : ξ) (i : ι b) {t : ℝ} (ht : t ∈ Icc (pulse j) (pulse j+dwell j)) :
    G.legLambda d₀ j0 b i (time j+pulse j+t)=
      G.α (time j+pulse j+t)*(G.qstar^S.r*S.B b+
       (G.qstar^S.r-G.qstar^(S.r-1))*d₀ b i) := by
  unfold HistoryGeometry.legLambda base
  rw [Pulses.profile_dwell (by simp) (by simp) hj
    (by linarith [ht.1]) (by linarith [ht.2])]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
/-- Exact root exponent of every true complete-leg diagonal entry. The pulse,
ramp, fall and final round rest are not discarded in the solution definition. -/
theorem HistoryGeometry.leg_root_limit (slot : Fin n → κ) (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b))
    (j0 : ℕ) (b : ξ) (i : ι b) {d : ℝ} (hd : 0 ≤ d)
    (hroot : d^2+S.p₀*d=S.β b*(G.qstar^S.r*S.B b+
        (G.qstar^S.r-G.qstar^(S.r-1))*d₀ b i)) :
    Tendsto (fun j => Real.log ((G.legU d₀ j0 j b+S.θ b • G.legV d₀ j0 j b) i i)/dwell j)
      atTop (𝓝 d) := by
  obtain ⟨N,hN,hc,hb,hp⟩ := G.legLambda_properties slot d₀ hd₀ j0 b
  let A : ℕ → ℝ → ℝ := fun j t => G.legLambda d₀ j0 b i (time j+pulse j+t)
  let p : ℕ → ℝ → ℝ := fun j t => G.drift (time j+pulse j+t)
  have hlow : ∀ᶠ j in atTop,∀ t ∈ Icc 0 (3*pulse j+dwell j),S.γ ≤ p j t := by
    obtain ⟨T,hT⟩ := eventually_atTop.1 G.driftLower
    filter_upwards [time_atTop.eventually_ge_atTop T] with j hj t ht
    apply hT
    linarith [pulse_pos j,ht.1]
  have hbound : ∀ j,∀ t ∈ Icc 0 (3*pulse j+dwell j),
      |A j t-p j t*d-d^2| ≤ N i+G.Mp*|d|+|d^2| := by
    intro j t _
    calc
      _ ≤ |A j t-p j t*d|+|d^2| := abs_sub _ _
      _ ≤ |A j t|+|p j t*d|+|d^2| := add_le_add_left (abs_sub _ _) _
      _ ≤ N i+G.Mp*|d|+|d^2| := by
        rw [abs_mul]
        exact add_le_add_left (add_le_add (hb i _) (mul_le_mul_of_nonneg_right (G.driftBound _) (abs_nonneg _))) _
  let W : ℝ := G.qstar^S.r*S.B b+(G.qstar^S.r-G.qstar^(S.r-1))*d₀ b i
  have hf : Tendsto (fun t => |G.α t*W-G.drift t*d-d^2|) atTop (𝓝 0) := by
    have hh := ((((G.αlimit b).mul_const W).sub (G.driftLimit.mul_const d)).sub_const (d^2)).abs
    have he : |S.β b*W-S.p₀*d-d^2|=0 := by
      rw [abs_eq_zero];dsimp [W] at * <;> linarith [hroot]
    simpa only [he] using hh
  have hsmall : ∀ ε>0,∀ᶠ j in atTop,∀ t ∈ Icc (pulse j) (pulse j+dwell j),
      |A j t-p j t*d-d^2| ≤ ε := by
    intro ε hε
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hf.eventually (eventually_lt_nhds hε))
    filter_upwards [time_atTop.eventually_ge_atTop T,eventually_ge_atTop j0] with j hj hj0 t ht
    have he := G.legLambda_dwell d₀ hj0 b i ht
    dsimp [A,p]
    rw [he]
    exact (hT _ (by linarith [pulse_pos j,ht.1])).le
  have hh := scalar_complete_leg_limit A p pulse dwell
    (fun j => (hc i).comp (continuous_const.add continuous_id))
    (fun j => G.driftContinuous.comp (continuous_const.add continuous_id))
    (hN i) G.Mpnonneg (fun _ _ => hb i _) (fun _ _ => G.driftBound _)
    (fun _ _ _ => hp i _) (S.hθ b).le hd S.hγ
    (fun j => (pulse_pos j).le) dwell_pos dwell_atTop_limit pulse_dwell_limit
    hlow hbound hsmall
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  ext j
  simp only [HistoryGeometry.legU,HistoryGeometry.legV,Matrix.add_apply,Matrix.smul_apply,
    Matrix.diagonal_apply_eq,smul_eq_mul]
  have he : time (j+1)-(time j+pulse j)=3*pulse j+dwell j := by rw [time_succ];ring
  rw [he]
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Pulses
open scoped Topology BigOperators
variable {L:ℕ} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
variable (F:Stream L target)

lemma leg_diagonal (j:ℕ) (l:Fin L) : F.legMatrix j l=Matrix.diagonal (F.legDiagonal j l) := by
  classical
  ext i k
  by_cases h:i=k
  · subst k;simp only [Matrix.diagonal_apply_eq,legDiagonal]
  · simp only [legMatrix,HistoryGeometry.legU,HistoryGeometry.legV,
      Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ h,smul_eq_mul,mul_zero,add_zero]

lemma leg_positive (j:ℕ) (l:Fin L) (i:Index l.val) : 0<F.legDiagonal j l i := by
  obtain ⟨D,hD,hp,_⟩ := (geometry L).leg_normalizer F.word.slot (fun l=>d0 l.val)
    (fun l=>by convert Dround_diagonal l.val using 1;simp only [geometry,system]) F.j0 j l
  rw [hD] at hp
  exact hp i

lemma leg_limit (l:Fin L) (i:Index l.val) :
    Tendsto (fun j=>Real.log (F.legDiagonal j l i)/dwell j) atTop (𝓝 (root l.val i)) := by
  apply (geometry L).leg_root_limit F.word.slot (fun l=>d0 l.val)
    (fun l=>by convert Dround_diagonal l.val using 1;simp only [geometry,system])
    F.j0 l i (root_pos l.val i).le
  change (root l.val i)^2+14*root l.val i=lambda l.val i
  nlinarith [root_eq l.val i]

lemma slip_bounds (j:ℕ) (l:Fin L) : F.slip j l∈Ioo (1/2:ℝ) (3/2) := by
  unfold slip
  split_ifs with h
  · exact (F.period j h l).choose_spec.1
  · norm_num

lemma factor_positive (j:ℕ) (l:Fin L) : 0<F.factor j l :=
  mul_pos (Real.exp_pos _) (lt_trans (by norm_num) (F.slip_bounds j l).1)

lemma period_factor {j:ℕ} (hj:F.j0≤j) (l:Fin L) :
    (geometry L).transmission F.word.slot F.s F.j0 j l=
      F.factor j l • (F.legMatrix j l*(target l:Matrix _ _ ℝ)) := by
  unfold factor slip
  rw [dite_eq_left hj]
  exact (F.period j hj l).choose_spec.2

lemma baseline_cost (j:ℕ) (l:Fin L) :
    |∫t in time j..time j+pulse j,(geometry L).baseline j l t|≤
      (theta l.val+(|B l.val|+|theta l.val|)/10*(30+beta))*pulse j := by
  have hclose (t:ℝ) : |alpha t-beta|≤30+beta := by
    have h := abs_sub (alpha t) beta
    rw [abs_of_pos beta_pos] at h
    linarith [alpha_bound t]
  have hpclose (t:ℝ) : |drift t-14|≤30+beta := by
    have h := abs_sub (drift t) (14:ℝ)
    rw [abs_of_pos (by norm_num : (0:ℝ)<14)] at h
    linarith [(drift_bounds t).2,beta_pos]
  have hb := actual_baseline_log_cost (α:=fun t=>alpha (time j+t))
    (p:=fun t=>drift (time j+t))
    (alpha_smooth.continuous.comp (continuous_const.add continuous_id))
    (drift_smooth.continuous.comp (continuous_const.add continuous_id))
    (M:=2) (Mp:=14) (B:=B l.val) (β:=beta) (p₀:=14) (θ:=theta l.val) (γ:=10)
    (δ:=30+beta) (T:=pulse j) (by norm_num) (by norm_num) (theta_pos l.val).le
    (by norm_num) (by linarith [beta_pos]) (pulse_pos j).le
    (fun t=>alpha_bound _) (fun t=>(drift_bounds _).2)
    (fun t _=>mul_nonneg (alpha_pos _).le (B_pos l.val).le) (theta_root l.val)
    (fun t _=>hclose _) (fun t _=>hpclose _) (fun t _=>(drift_bounds _).1)
  have he : (∫t in time j..time j+pulse j,(geometry L).baseline j l t)=
      ∫t in (0:ℝ)..pulse j,scalarBaseline (fun u=>alpha (time j+u)*B l.val)
        (fun u=>drift (time j+u)) (theta l.val) t := by
    calc
      _ = ∫t in (0:ℝ)..pulse j,(geometry L).baseline j l (time j+t) := by
        rw [intervalIntegral.integral_comp_add_left];simp only [add_zero]
      _ = _ := ?_
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (pulse_pos j).le] at ht
    simp only [HistoryGeometry.baseline,geometry,system,add_sub_cancel_left,max_eq_right ht.1]
  rw [he]
  exact hb

lemma factor_log_bound (l:Fin L) : ∃C:ℝ,∀ᶠ j in atTop,|Real.log (F.factor j l)|≤C*pulse j := by
  let V:=theta l.val+(|B l.val|+|theta l.val|)/10*(30+beta)
  refine ⟨V+Real.log 2,?_⟩
  filter_upwards [pulse_atTop_limit.eventually_ge_atTop 1] with j hj
  have h := (lifted_target_log (F.slip_bounds j l) (baseline_cost j l)).2
  change |Real.log (F.factor j l)|≤V*pulse j+Real.log 2 at h
  exact h.trans (by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)])

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling Pulses
open scoped Topology BigOperators InnerProductSpace

lemma selectedIndex_injective (l:Fin L) : Function.Injective (selectedIndex l) :=
  Subtype.val_injective.comp (selectionEquiv l).injective

lemma cyclePermutation_apply (l:Fin L) (i:SelectedIndex l) :
    cyclePermutation l (selectedIndex l i)=selectedIndex l (finRotate (selectionCount l) i) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image _ _ i

lemma selectedBasis_norm (l:Fin L) (i:SelectedIndex l) : ‖selectedBasis l i‖=1 :=
  (basis l.val).norm_eq_one _
lemma selectedBasis_independent (l:Fin L) : LinearIndependent ℝ (selectedBasis l) :=
  (basis l.val).toBasis.linearIndependent.comp (selectedIndex l) (selectedIndex_injective l)

lemma selectedRoot_sum (l:Fin L) :
    (∑i:SelectedIndex l,root l.val (selectedIndex l i))=∑j∈selected l,root l.val j := by
  classical
  change (∑i:SelectedIndex l,(fun j:{j//j∈selected l}=>root l.val j.val) (selectionEquiv l i))=_
  calc
    _ = ∑j:{j//j∈selected l},root l.val j.val := Equiv.sum_comp (selectionEquiv l) _
    _ = _ := Finset.sum_coe_sort (selected l) (fun j=>root l.val j)

lemma meanRoot_pos (l:Fin L) : 0 < meanRoot l := by
  apply div_pos
  · exact Finset.sum_pos (fun i _=>root_pos l.val _) Finset.univ_nonempty
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))

lemma meanRoot_lt (l:Fin L) : meanRoot l<50000 := by
  rw [meanRoot,div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))),selectedRoot_sum]
  rw [← selected_card]
  exact selected_mean l

namespace Stream
variable (F:Stream L cycleTarget)

lemma virtualTransfer_action (l:Fin L) (j:ℕ) (i:SelectedIndex l) :
    F.virtualTransfer l j (selectedBasis l i)=
      (F.factor j l*(if selectedIndex l i=selectedIndex l 0 then ((cyclePermutation l).sign:ℝ) else 1)*
        F.legDiagonal j l (selectedIndex l (finRotate (selectionCount l) i))) •
        selectedBasis l (finRotate (selectionCount l) i) := by
  rw [virtualTransfer,selectedBasis,weightedCycle_action,cyclePermutation_apply]
  rfl

lemma virtualTransfer_injective (l:Fin L) (j:ℕ) : Function.Injective (F.virtualTransfer l j) :=
  weightedCycle_injective _ _ _ (F.factor_positive j l).ne' (fun i=>(F.leg_positive j l i).ne')

lemma virtualTransfer_matrix (l:Fin L) {j:ℕ} (hj:F.j0≤j) :
    orthogonalMatrix (basis l.val) (F.virtualTransfer l j)=
      (geometry L).transmission F.word.slot F.s F.j0 j l := by
  rw [virtualTransfer,weightedCycle,fromMatrix_matrix,F.period_factor hj,F.leg_diagonal]
  rfl

lemma virtualOrbit_rate (l:Fin L) (i:SelectedIndex l) :
    Tendsto (fun j=>Real.log ‖transferOrbit (F.virtualTransfer l) (selectedBasis l i) j‖/time j)
      atTop (𝓝 (meanRoot l)) := by
  let d := fun j k=>F.legDiagonal j l (selectedIndex l (finRotate (selectionCount l) k))
  let d₀ := fun k=>root l.val (selectedIndex l (finRotate (selectionCount l) k))
  let e := fun j k=>Real.log (d j k)/dwell j-d₀ k
  have he (k:SelectedIndex l) : Tendsto (fun j=>e j k) atTop (𝓝 0) := by
    simpa only [e,d,d₀,sub_self] using (F.leg_limit l (selectedIndex l (finRotate (selectionCount l) k))).sub_const (d₀ k)
  have hlog (j:ℕ) (k:SelectedIndex l) : Real.log (d j k)=dwell j*(d₀ k+e j k) := by
    dsimp only [e]
    field_simp [(dwell_pos j).ne']
    ring
  obtain ⟨C,hC⟩:=F.factor_log_bound l
  have h := endpoint_operator_rate (selectedBasis l) (selectedBasis_norm l)
    (fun k=>if selectedIndex l k=selectedIndex l 0 then ((cyclePermutation l).sign:ℝ) else 1)
    (fun j=>F.factor j l) d (F.virtualTransfer l) (F.virtualTransfer_action l)
    (fun k=>signedPermutation_abs_sign _ _ _) (fun j=>F.factor_positive j l)
    (fun j k=>F.leg_positive j l _) d₀ e hlog he hC i
  have hm : (∑k:SelectedIndex l,d₀ k)/(selectionCount l:ℝ)=meanRoot l := by
    unfold d₀ meanRoot
    exact congrArg (fun z:ℝ=>z/(selectionCount l:ℝ))
      (Equiv.sum_comp (finRotate (selectionCount l)) (fun k=>root l.val (selectedIndex l k)))
  rw [hm] at h
  exact h

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace HarmonicCounterexample.GlobalGrowth
open scoped Topology
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ode_local_log_bound {Y : ℝ → E} {P : ℝ → E →L[ℝ] E}
    {a b t C : ℝ} (hC : 0 ≤ C) (ht : t ∈ Icc a b)
    (hY : ∀ s ∈ Icc a b,HasDerivAt Y (P s (Y s)) s)
    (hP : ∀ s ∈ Icc a b,‖P s‖ ≤ C) (hnz : ∀ s ∈ Icc a b,Y s ≠ 0) :
    Real.log ‖Y t‖ ≤ Real.log ‖Y a‖+C*(b-a) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hgrowth := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hY s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hY s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (le_refl ‖Y a‖)
    (K := C) (ε := 0) (fun s hs => by
      simp only [add_zero]
      exact (P s).le_opNorm (Y s) |>.trans
        (mul_le_mul_of_nonneg_right (hP s ⟨hs.1,hs.2.le⟩) (norm_nonneg _))) t ht
  rw [gronwallBound_ε0] at hgrowth
  have hna : 0 < ‖Y a‖ := norm_pos_iff.2 (hnz a ha)
  have hnt : 0 < ‖Y t‖ := norm_pos_iff.2 (hnz t ht)
  have hlog := Real.log_le_log hnt hgrowth
  rw [Real.log_mul hna.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  exact hlog.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC))

/-- Actual bounded Riccati ODEs have the source's all-real-time logarithmic
bound. No local log-growth estimate is supplied as an extra assumption. -/
theorem ode_all_time_log_growth {Y : ℝ → E} {P : ℝ → E →L[ℝ] E}
    {τ : ℕ → ℝ} {d α C : ℝ}
    (hτ : Tendsto τ atTop atTop) (hτpos : ∀ j,0 < τ j)
    (hend : Tendsto (fun j => Real.log ‖Y (τ j)‖/τ j) atTop (𝓝 d))
    (hduration : Tendsto (fun j => (τ (j+1)-τ j)/τ j) atTop (𝓝 0))
    (hC : 0 ≤ C) (hY : ∀ t,HasDerivAt Y (P t (Y t)) t)
    (hP : ∀ᶠ t in atTop,‖P t‖ ≤ C) (hnz : ∀ t,Y t ≠ 0)
    (hd : 0 ≤ d) (hα : d < α) :
    ∀ᶠ t in atTop,Real.log ‖Y t‖ ≤ α*t := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hP
  have he : ∀ᶠ j in atTop,a ≤ τ j := hτ.eventually (eventually_ge_atTop a)
  apply all_time_log_bound (C := C) hτ hτpos hend hduration ?_ hd hα
  filter_upwards [he] with j hj t ht
  exact ode_local_log_bound hC ht (fun s _ => hY s)
    (fun s hs => ha s (hj.trans hs.1)) (fun s _ => hnz s)

/-- A polynomial bound at EVERY sufficiently large radius, derived from the
actual ODE and the endpoint limit. -/
theorem ode_radial_growth {Y : ℝ → E} {P : ℝ → E →L[ℝ] E}
    {τ : ℕ → ℝ} {d α C : ℝ}
    (hτ : Tendsto τ atTop atTop) (hτpos : ∀ j,0 < τ j)
    (hend : Tendsto (fun j => Real.log ‖Y (τ j)‖/τ j) atTop (𝓝 d))
    (hduration : Tendsto (fun j => (τ (j+1)-τ j)/τ j) atTop (𝓝 0))
    (hC : 0 ≤ C) (hY : ∀ t,HasDerivAt Y (P t (Y t)) t)
    (hP : ∀ᶠ t in atTop,‖P t‖ ≤ C) (hnz : ∀ t,Y t ≠ 0)
    (hd : 0 ≤ d) (hα : d < α) :
    ∀ᶠ r in atTop,‖Y (Real.log r)‖ ≤ r^α :=
  radial_power_bound (fun _ => norm_nonneg _)
    (ode_all_time_log_growth hτ hτpos hend hduration hC hY hP hnz hd hα)

end HarmonicCounterexample.GlobalGrowth

end

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace HarmonicCounterexample.LinearODE
open Filter
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- True smooth coefficient solutions with an endpoint rate satisfy power
bounds at ALL sufficiently large radii. The uniform Riccati bound and all-time
nonvanishing are produced from the angular coefficients and Euclidean core. -/
theorem actual_regular_radial_growth {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAs : ∀ t x y,inner ℝ (A t x) y=inner ℝ x (A t y))
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B a : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {x : E} (hx : x ≠ 0)
    {τ : ℕ → ℝ} {d α : ℝ} (hτ : Tendsto τ atTop atTop) (hτp : ∀ j,0 < τ j)
    (hend : Tendsto (fun j => Real.log ‖regularAt A p l a x (τ j)‖/τ j) atTop (𝓝 d))
    (hdur : Tendsto (fun j => (τ (j+1)-τ j)/τ j) atTop (𝓝 0))
    (hd : 0 ≤ d) (hα : d < α) :
    ∀ᶠ r in atTop,‖regularAt A p l a x (Real.log r)‖ ≤ r^α := by
  have hu (t : ℝ) := actual_value_unit_all_time hA hp hMA hMp hAn hpn hAp hl hAc hpc t
  have hi : Function.Injective (Ring.inverse (operatorValue A p l a) : E →L[ℝ] E) := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.1 ?_).1
    exact (hu a).ringInverse
  have hxn : Ring.inverse (operatorValue A p l a) x ≠ 0 := by
    intro he
    apply hx
    apply hi
    simpa using he
  have hyn (t : ℝ) : regularAt A p l a x t ≠ 0 := by
    intro he
    apply hxn
    apply (ContinuousLinearMap.isUnit_iff_bijective.1 (hu t)).1
    simpa only [regularAt,map_zero] using he
  have hder (t : ℝ) : HasDerivAt (regularAt A p l a x)
      (slope A p l t (regularAt A p l a x t)) t := by
    have he := (operatorValue_deriv hA hp hMA hMp hAn hpn l t).clm_apply
      (hasDerivAt_const t (Ring.inverse (operatorValue A p l a) x))
    simp only [map_zero,add_zero] at he
    rw [← slope_value (hu t)] at he
    exact he
  apply HarmonicCounterexample.GlobalGrowth.ode_radial_growth hτ hτp hend hdur
    (C := l+MA+Mp+1) (by linarith) hder ?_ hyn hd hα
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact actual_slope_norm_bound hA hp hMA hMp hAn hpn hAs hAp hl hAc hpc ht

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE
open scoped Topology ContDiff InnerProductSpace
variable {L:ℕ} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
variable (F:Stream L target)

lemma bound_nonneg (l:Fin L) : 0≤F.bound l := (geometry L).bound_nonneg F.word.slot l
lemma A_smooth (l:Fin L) : ContDiff ℝ ∞ (F.A l) :=
  (geometry L).coefficient_smooth F.word.slot F.s F.j0 F.packet l
lemma A_bound (l:Fin L) (t:ℝ) : ‖F.A l t‖≤F.bound l :=
  (geometry L).coefficient_bound F.word.slot F.s F.j0 F.packet l t
lemma A_nonnegative (l:Fin L) (t:ℝ) (x:H l.val) : 0 ≤ inner ℝ x (F.A l t x) :=
  (geometry L).coefficient_nonnegative F.word.slot F.s F.j0 F.packet l t x
lemma A_symmetric (l:Fin L) (t:ℝ) (x y:H l.val) :
    inner ℝ (F.A l t x) y=inner ℝ x (F.A l t y) :=
  (geometry L).coefficient_symmetric F.word.slot F.s F.j0 F.packet l t x y
lemma A_center (l:Fin L) (t:ℝ) (ht:t≤0) (x:H l.val) :
    F.A l t x=(degree l.val*(degree l.val+14)) • x :=
  (geometry L).coefficient_center F.word.slot F.s F.j0 l t ht x
lemma A_eq (l:Fin L) : F.A l=fun t=>Angular.angularOperator (F.J t) (l.val+2) (F.c t) (F.q t) :=
  funext (F.coefficient_eq l)

lemma value_unit (l:Fin L) (t:ℝ) : IsUnit (operatorValue (F.A l) drift (degree l.val) t) :=
  actual_value_unit_all_time (F.A_smooth l).continuous drift_smooth.continuous
    (F.bound_nonneg l) (by norm_num) (F.A_bound l) (fun t=>(drift_bounds t).2)
    (F.A_nonnegative l) (degree_pos l.val) (F.A_center l) drift_center t

lemma degree_cast (l:Fin L) : degree l.val=((l.val+2:ℕ):ℝ) := by simp only [degree,Nat.cast_add,Nat.cast_ofNat]

lemma angular_smooth (l:Fin L) : ContDiff ℝ ∞
    (fun t=>Angular.angularOperator (F.J t) (l.val+2) (F.c t) (F.q t)) :=
  F.A_eq l ▸ F.A_smooth l
lemma angular_bound (l:Fin L) (t:ℝ) :
    ‖Angular.angularOperator (F.J t) (l.val+2) (F.c t) (F.q t)‖≤F.bound l := by
  rw [←F.coefficient_eq]
  exact F.A_bound l t

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling
open scoped Topology InnerProductSpace
namespace Stream
variable (F:Stream L cycleTarget)

lemma orbitOperator_apply (l:Fin L) (x:H l.val) :
    F.orbitOperator l x=transferOrbit (F.virtualTransfer l) x F.j0 :=
  ((transferOrbit_linear (F.virtualTransfer l) F.j0).choose_spec x).symm
lemma orbitOperator_injective (l:Fin L) : Function.Injective (F.orbitOperator l) := by
  intro x y h
  apply transferOrbit_injective (F.virtualTransfer l) (F.virtualTransfer_injective l) F.j0
  simpa only [F.orbitOperator_apply] using h

lemma initialOperator_injective (l:Fin L) : Function.Injective (F.initialOperator l) :=
  (ContinuousLinearMap.isUnit_iff_bijective.mp (F.value_unit l (time F.j0)).ringInverse).1.comp
    (F.orbitOperator_injective l)

lemma initialPolynomial_independent (l:Fin L) : LinearIndependent ℝ (F.initialPolynomial l) :=
  (selectedBasis_independent l).map' (F.initialOperator l).toLinearMap
    (LinearMap.ker_eq_bot.mpr (F.initialOperator_injective l))
lemma initialPolynomial_eq (l:Fin L) (i:SelectedIndex l) : F.initialPolynomial l i=
    Ring.inverse (operatorValue (F.A l) drift (degree l.val) (time F.j0))
      (transferOrbit (F.virtualTransfer l) (selectedBasis l i) F.j0) := by
  change (Ring.inverse (operatorValue (F.A l) drift (degree l.val) (time F.j0)) : H l.val→L[ℝ]H l.val) (F.orbitOperator l (selectedBasis l i))=_
  rw [F.orbitOperator_apply]

lemma virtualTransfer_actual (l:Fin L) {j:ℕ} (hj:F.j0≤j) :
    F.virtualTransfer l j=operatorValue (F.A l) drift (degree l.val) (time (j+1))*
      Ring.inverse (operatorValue (F.A l) drift (degree l.val) (time j)) := by
  apply orthogonalMatrix_injective (basis l.val)
  rw [F.virtualTransfer_matrix l hj]
  rfl

lemma trajectory_initial (l:Fin L) (i:SelectedIndex l) :
    F.trajectory l i (time F.j0)=transferOrbit (F.virtualTransfer l) (selectedBasis l i) F.j0 := by
  unfold trajectory
  rw [F.initialPolynomial_eq]
  change (operatorValue (F.A l) drift (degree l.val) (time F.j0)*Ring.inverse (operatorValue (F.A l) drift (degree l.val) (time F.j0))) (transferOrbit (F.virtualTransfer l) (selectedBasis l i) F.j0)=_
  rw [Ring.mul_inverse_cancel _ (F.value_unit l (time F.j0)),one_apply_eq_self]

lemma trajectory_step (l:Fin L) (i:SelectedIndex l) {j:ℕ} (hj:F.j0≤j) :
    F.trajectory l i (time (j+1))=F.virtualTransfer l j (F.trajectory l i (time j)) := by
  rw [F.virtualTransfer_actual l hj]
  change _=((operatorValue (F.A l) drift (degree l.val) (time (j+1))*
    Ring.inverse (operatorValue (F.A l) drift (degree l.val) (time j)))*
    operatorValue (F.A l) drift (degree l.val) (time j)) (F.initialPolynomial l i)
  rw [mul_assoc,Ring.inverse_mul_cancel _ (F.value_unit l (time j)),mul_one]
  rfl

lemma trajectory_samples (l:Fin L) (i:SelectedIndex l) (j:ℕ) (hj:F.j0≤j) :
    F.trajectory l i (time j)=transferOrbit (F.virtualTransfer l) (selectedBasis l i) j := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hj
  induction m with
  | zero => simpa only [Nat.add_zero] using F.trajectory_initial l i
  | succ m ih =>
    rw [Nat.add_succ,F.trajectory_step l i (Nat.le_add_right _ _),ih (Nat.le_add_right _ _),transferOrbit]

lemma trajectory_rate (l:Fin L) (i:SelectedIndex l) :
    Tendsto (fun j=>Real.log ‖F.trajectory l i (time j)‖/time j) atTop (𝓝 (meanRoot l)) := by
  apply (F.virtualOrbit_rate l i).congr'
  filter_upwards [eventually_ge_atTop F.j0] with j hj
  rw [F.trajectory_samples l i j hj]

lemma orbit_nonzero (l:Fin L) (i:SelectedIndex l) :
    transferOrbit (F.virtualTransfer l) (selectedBasis l i) F.j0≠0 := by
  intro h
  have hz : selectedBasis l i=0 := by
    apply F.orbitOperator_injective l
    rw [F.orbitOperator_apply,h,map_zero]
  have hn := selectedBasis_norm l i
  rw [hz,norm_zero] at hn
  norm_num at hn

lemma trajectory_regularAt (l:Fin L) (i:SelectedIndex l) : F.trajectory l i=
    regularAt (F.A l) drift (degree l.val) (time F.j0)
      (transferOrbit (F.virtualTransfer l) (selectedBasis l i) F.j0) := by
  funext t
  rw [trajectory,F.initialPolynomial_eq]
  rfl

lemma trajectory_radial_growth (l:Fin L) (i:SelectedIndex l) :
    ∀ᶠ r in atTop,‖F.trajectory l i (Real.log r)‖ ≤ r^(50000:ℝ) := by
  have hend := F.trajectory_rate l i
  rw [F.trajectory_regularAt l i] at hend
  have h := actual_regular_radial_growth (a:=time F.j0)
    (F.A_smooth l).continuous drift_smooth.continuous
    (F.bound_nonneg l) (by norm_num) (F.A_bound l) (fun t=>(drift_bounds t).2)
    (F.A_symmetric l) (F.A_nonnegative l) (degree_pos l.val) (F.A_center l) drift_center
    (F.orbit_nonzero l i) time_atTop time_pos hend
    duration_time (meanRoot_pos l).le (meanRoot_lt l)
  rw [←F.trajectory_regularAt l i] at h
  exact h

lemma trajectory_exp_growth (l:Fin L) (i:SelectedIndex l) :
    ∃T:ℝ,∀t,T≤t→‖F.trajectory l i t‖≤Real.exp ((50000:ℝ)*t) := by
  have h := Real.tendsto_exp_atTop.eventually (F.trajectory_radial_growth l i)
  simp only [Real.log_exp,←Real.exp_mul] at h
  apply eventually_atTop.mp
  filter_upwards [h] with t ht
  rwa [mul_comm t (50000:ℝ)] at ht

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

variable {J : ℝ → ComplexStructure (Fin n)} {c q d : ℝ → ℝ}
variable (hA : ContDiff ℝ ∞ (fun t => angularOperator (J t) l (c t) (q t)))
  (hd : ContDiff ℝ ∞ d) {MA Md : ℝ} (hMA : 0 ≤ MA) (hMd : 0 ≤ Md)
  (hAn : ∀ t, ‖angularOperator (J t) l (c t) (q t)‖ ≤ MA)
  (hdn : ∀ t, |d t| ≤ Md)
  (hc : ∀ t ≤ 0,c t = 1) (hq : ∀ t ≤ 0,q t = 1)
  (hdi : ∀ t ≤ 0,d t = (n:ℝ)-2)

include hA hd hMA hMd hAn hdn hc hq hdi in
lemma regularValue_core (P : harmonicPolynomials n l) {t : ℝ} (ht : t ≤ 0) :
    regularValue J l c q d P t = Real.exp ((l:ℝ)*t) • P := by
  apply value_euclidean_tail hA.continuous hd.continuous hMA hMd hAn hdn _ hdi P ht
  intro s hs v
  rw [hc s hs,hq s hs,angularOperator_round]
  simp only [inv_one,one_mul,_root_.smul_apply,one_apply_eq_self,roundEigenvalue]
  congr 1; ring

include hA hd hMA hMd hAn hdn hc hq hdi in
lemma regularHarmonic_core (B : Basis ι ℝ (harmonicPolynomials n l))
    (P : harmonicPolynomials n l) {x : Space n} (hx : squareRadius x < 1) :
    regularHarmonic B J c q d P x = evaluate (P : PolynomialSpace n) x := by
  have hh (t : ℝ) (ht : t ≤ 0) :
      coordinates B (regularValue J l c q d P t) = Real.exp ((l:ℝ)*t) • coordinates B P := by
    rw [regularValue_core hA hd hMA hMd hAn hdn hc hq hdi P ht,map_smul]
  rw [regularHarmonic,synthesized_core_eq hh hx,evaluate_sum]
  simpa only [evaluate_smul] using basis_evaluate B P x

include hA hd hMA hMd hAn hdn hc hq hdi in
lemma regularHarmonic_smooth (B : Basis ι ℝ (harmonicPolynomials n l))
    (P : harmonicPolynomials n l) : ContDiff ℝ ∞ (regularHarmonic B J c q d P) := by
  apply synthesized_smooth (fun i => evaluate_smooth _)
  · exact (coordinates B).contDiff.comp (value_smooth hA hd hMA hMd hAn hdn l P)
  · intro t ht
    rw [regularValue_core hA hd hMA hMd hAn hdn hc hq hdi P ht,map_smul]

include hA hd hMA hMd hAn hdn hc hq hdi in
lemma regularHarmonic_harmonic (B : Basis ι ℝ (harmonicPolynomials n l))
    (P : harmonicPolynomials n l) (g : SmoothMetric n)
    (hg0 : ∀ᶠ x in 𝓝 0,g.coeff x = 1)
    (hc0 : ∀ t,c t ≠ 0) (hq0 : ∀ t,q t ≠ 0) (u v : ℝ → ℝ)
    (hdv : ∀ t,d t = (n:ℝ)-2+((n:ℝ)-1)*u t+v t)
    (hginv : ∀ x, x ≠ 0 → (g.coeff x)⁻¹ =
      polarTensor (J (logRadius x)) x (c (logRadius x))⁻¹ (c (logRadius x)*q (logRadius x))⁻¹)
    (hgcon : ∀ x,x ≠ 0 → ∀ k i j,christoffel g x k i j =
      normalizedConnectionCoeff (J (logRadius x)) x (c (logRadius x)) (q (logRadius x))
        (u (logRadius x)) (v (logRadius x)) k i j) :
    ∀ x,laplaceBeltrami g (regularHarmonic B J c q d P) x = 0 := by
  intro x
  by_cases hx : x = 0
  · subst x
    apply synthesized_harmonic_at_zero g hg0 (fun i => B i)
    intro t ht
    rw [regularValue_core hA hd hMA hMd hAn hdn hc hq hdi P ht,map_smul]
  · let A := fun t => angularOperator (J t) l (c t) (q t)
    let Y := fun t => coordinates B (regularValue J l c q d P t)
    let Y1 := fun t => coordinates B (velocity A d l P t)
    let Y2 := fun t => coordinates B (A t (value A d l P t)-d t • velocity A d l P t)
    let heval (i : ι) : (harmonicPolynomials n l →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj i).comp (coordinates B).toContinuousLinearMap
    have hY (t : ℝ) (i : ι) : HasDerivAt (fun s => Y s i) (Y1 t i) t :=
      (heval i).hasFDerivAt.comp_hasDerivAt t
        (value_deriv hA.continuous hd.continuous hMA hMd hAn hdn l P t)
    have hY1 (t : ℝ) (i : ι) : HasDerivAt (fun s => Y1 s i) (Y2 t i) t :=
      (heval i).hasFDerivAt.comp_hasDerivAt t
        (velocity_deriv hA.continuous hd.continuous hMA hMd hAn hdn l P t)
    apply synthesized_harmonic_at_ne_zero g (J (logRadius x)) hY hY1
      (fun i => evaluate_smooth _) (fun i => harmonicPolynomials_euler (B i))
      (fun i => harmonicPolynomials_harmonic (B i)) hx (hc0 _) (hq0 _)
      (u (logRadius x)) (v (logRadius x)) (hginv x hx) (hgcon x hx)
      (fun i j => coordinates B ((rotationCLM (J (logRadius x)) l*
        rotationCLM (J (logRadius x)) l) (B i)) j)
      (fun i => square_rotation_basis_evaluate B (J (logRadius x)) i x)
    intro i
    change coordinates B (A (logRadius x) (value A d l P (logRadius x))-
      d (logRadius x) • velocity A d l P (logRadius x)) i + _ = _
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [angularOperator_basis_coordinates,hdv,roundEigenvalue]
    dsimp only [Y1,Y,regularValue,A]
    rw [_root_.mul_inv_rev]
    ring

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.GlobalGrowth

/-- Smoothness cannot by itself be substituted for the all-point growth bound.
This compact absorption lemma supplies the missing uniform constant. -/
theorem absorb_compact {E : Type*} [TopologicalSpace E]
    (u r : E → ℝ) (hu : Continuous u) (hr : ∀ x, 0 ≤ r x)
    (hcompact : ∀ R, IsCompact {x | r x ≤ R}) (k : ℕ)
    {D R : ℝ} (houtside : ∀ x, R ≤ r x → |u x| ≤ D * (1+r x)^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1+r x)^k := by
  obtain ⟨B, hB⟩ := (hcompact R).exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max 0 (max B D), le_max_left _ _, ?_⟩
  intro x
  have hpow : 1 ≤ (1+r x)^k := one_le_pow₀ (by linarith [hr x])
  have hC : 0 ≤ max 0 (max B D) := le_max_left _ _
  by_cases hx : R ≤ r x
  · exact (houtside x hx).trans (mul_le_mul_of_nonneg_right
      ((le_max_right B D).trans (le_max_right 0 (max B D))) (by positivity))
  · have hb : |u x| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB x (le_of_not_ge hx)
    calc
      |u x| ≤ B := hb
      _ ≤ max 0 (max B D) := (le_max_left B D).trans (le_max_right 0 (max B D))
      _ ≤ max 0 (max B D) * (1+r x)^k := by nlinarith

/-- The finite-dimensional angular norm estimate is uniform over the entire
compact link, not just at a finite set of angles. -/
theorem angular_bound {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (φ : ι → X → ℝ)
    (hφ : ∀ i, ContinuousOn (φ i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ι → ℝ) (x : X), x ∈ K →
      |∑ i, y i * φ i x| ≤ C * ‖y‖ := by
  classical
  choose B hB using fun i => hK.exists_bound_of_continuousOn (hφ i)
  refine ⟨∑ i, max 0 (B i), Finset.sum_nonneg (fun i _ => le_max_left _ _), ?_⟩
  intro y x hx
  calc
    |∑ i, y i * φ i x| ≤ ∑ i, |y i * φ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, max 0 (B i) * ‖y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hb : |φ i x| ≤ max 0 (B i) := by
        simpa only [Real.norm_eq_abs] using (hB i x hx).trans (le_max_right 0 (B i))
      have hy : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
      calc
        |y i| * |φ i x| ≤ ‖y‖ * max 0 (B i) :=
          mul_le_mul hy hb (abs_nonneg _) (norm_nonneg _)
        _ = max 0 (B i) * ‖y‖ := mul_comm _ _
    _ = (∑ i, max 0 (B i)) * ‖y‖ := (Finset.sum_mul ..).symm

end HarmonicCounterexample.GlobalGrowth

end

noncomputable section


namespace HarmonicCounterexample.Angular
open Module Matrix Berger Cartesian LinearODE
open scoped ContDiff
variable {n l : ℕ} {ι : Type*} [Fintype ι]

lemma normalized_point_norm {x : Space n} (hx : x ≠ 0) :
    ‖(radius x)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (radius_pos hx))]
  calc
    (radius x)⁻¹ * ‖x‖ ≤ (radius x)⁻¹ * radius x :=
      mul_le_mul_of_nonneg_left (norm_le_radius x) (inv_nonneg.2 (radius_nonneg x))
    _ = 1 := inv_mul_cancel₀ (radius_pos hx).ne'

lemma synthesized_normalized (B : Basis ι ℝ (harmonicPolynomials n l))
    (Y : ℝ → ι → ℝ) {x : Space n} (hx : x ≠ 0) :
    synthesized l (fun i => evaluate (B i : PolynomialSpace n)) Y x =
      ∑ i, Y (logRadius x) i * evaluate (B i : PolynomialSpace n) ((radius x)⁻¹ • x) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluate_homogeneous (B i).property.1]
  have he : Real.exp (-(l:ℝ)*logRadius x) = ((radius x)⁻¹)^l := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,exp_logRadius hx,inv_pow]
  simp only [regularCoefficient,he]
  ring

/-- A true uniform sphere estimate for every time of the actual polynomial
synthesis, not a finite sampling of directions. -/
lemma synthesized_angular_bound (B : Basis ι ℝ (harmonicPolynomials n l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ → ι → ℝ) (x : Space n), x ≠ 0 →
      |synthesized l (fun i => evaluate (B i : PolynomialSpace n)) Y x| ≤
        C * ‖Y (logRadius x)‖ := by
  obtain ⟨C,hC,h⟩ := GlobalGrowth.angular_bound (Metric.closedBall (0 : Space n) 1)
    (isCompact_closedBall _ _) (fun i => evaluate (B i : PolynomialSpace n))
    (fun i => (evaluate_smooth _).continuous.continuousOn)
  refine ⟨C,hC,?_⟩
  intro Y x hx
  rw [synthesized_normalized B Y hx]
  apply h
  simpa only [Metric.mem_closedBall,dist_zero_right] using normalized_point_norm hx

/-- The all-point polynomial bound from a genuine coefficient-flow bound.
The compact core is absorbed using the actual smooth global function. -/
lemma synthesized_growth (B : Basis ι ℝ (harmonicPolynomials n l))
    (Y : ℝ → ι → ℝ) (k : ℕ)
    (hs : Continuous (synthesized l (fun i => evaluate (B i : PolynomialSpace n)) Y))
    {D T : ℝ} (hD : 0 ≤ D)
    (hY : ∀ t, T ≤ t → ‖Y t‖ ≤ D*Real.exp ((k:ℝ)*t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      |synthesized l (fun i => evaluate (B i : PolynomialSpace n)) Y x| ≤
        C*(1+radius x)^k := by
  obtain ⟨A,hA,ha⟩ := synthesized_angular_bound B
  apply GlobalGrowth.absorb_compact _ radius hs radius_nonneg radius_sublevel_compact k
    (D := A*D) (R := Real.exp T)
  intro x hx
  have hr : 0 < radius x := (Real.exp_pos T).trans_le hx
  have hx0 : x ≠ 0 := by intro h; subst x; simp [radius] at hr
  have ht : T ≤ logRadius x := by
    rw [logRadius_eq_log_radius x,Real.le_log_iff_exp_le hr]
    exact hx
  calc
    _ ≤ A*‖Y (logRadius x)‖ := ha Y x hx0
    _ ≤ A*(D*Real.exp ((k:ℝ)*logRadius x)) := mul_le_mul_of_nonneg_left (hY _ ht) hA
    _ = A*D*(radius x)^k := by rw [Real.exp_nat_mul,exp_logRadius hx0]; ring
    _ ≤ A*D*(1+radius x)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_nonneg x) (by linarith) k) (mul_nonneg hA hD)

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Angular
open MvPolynomial Cartesian
open scoped BigOperators
variable {n : ℕ}

/-- Independence in distinct homogeneous degrees, retaining all coefficients. -/
lemma independent_homogeneous_family {δ : Type*} [Fintype δ]
    {ι : δ → Type*} [∀ d,Fintype (ι d)] (degree : δ → ℕ)
    (hdegree : Function.Injective degree)
    (P : (d : δ) → ι d → PolynomialSpace n)
    (hP : ∀ d j,P d j ∈ homogeneousSubmodule (Fin n) ℝ (degree d))
    (hli : ∀ d,LinearIndependent ℝ (P d)) :
    LinearIndependent ℝ (fun i : Sigma ι => P i.1 i.2) := by
  classical
  apply Fintype.linearIndependent_iff.2
  intro c hc i
  obtain ⟨d,i⟩ := i
  have he := congrArg (homogeneousComponent (degree d)) hc
  simp only [map_sum,map_smul,map_zero] at he
  simp_rw [homogeneousComponent_of_mem (hP _ _),hdegree.eq_iff] at he
  rw [Fintype.sum_sigma] at he
  have he' : ∑ j,c ⟨d,j⟩ • P d j = 0 := by simpa using he
  exact Fintype.linearIndependent_iff.1 (hli d) _ he' i

lemma coreEvaluation_injective : Function.Injective (coreEvaluation (n := n)) := by
  intro P Q h
  apply evaluate_eq_of_core
  intro x hx
  exact congrFun h ⟨x,hx⟩

/-- Core independence proves independence of the global functions. No unproved
unique-continuation principle is used. -/
lemma independent_of_core {ι : Type*} (P : ι → PolynomialSpace n)
    (hP : LinearIndependent ℝ P) (f : ι → Space n → ℝ)
    (hf : ∀ i x,squareRadius x < 1 → f i x = evaluate (P i) x) :
    LinearIndependent ℝ f := by
  have hi := hP.map' coreEvaluation (LinearMap.ker_eq_bot.2 coreEvaluation_injective)
  have he : coreRestriction ∘ f = coreEvaluation ∘ P := by
    funext i x
    exact hf i x.1 x.2
  exact LinearIndependent.of_comp coreRestriction (he ▸ hi)

/-- The complete finite-family independence bridge for the degree-by-degree
center-regular harmonic producer in the manuscript. -/
theorem independent_across_degrees {δ : Type*} [Fintype δ]
    {ι : δ → Type*} [∀ d,Fintype (ι d)] (degree : δ → ℕ)
    (hdegree : Function.Injective degree)
    (P : (d : δ) → ι d → harmonicPolynomials n (degree d))
    (hP : ∀ d,LinearIndependent ℝ (P d))
    (f : Sigma ι → Space n → ℝ)
    (hf : ∀ i x,squareRadius x < 1 → f i x = evaluate (P i.1 i.2) x) :
    LinearIndependent ℝ f := by
  apply independent_of_core (fun i => (P i.1 i.2 : PolynomialSpace n)) _ f hf
  apply independent_homogeneous_family degree hdegree (fun d j => (P d j : PolynomialSpace n))
  · exact fun d j => (P d j).property.1
  · intro d
    exact (hP d).map' (harmonicPolynomials n (degree d)).subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective)

end HarmonicCounterexample.Angular

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling Angular Berger Cartesian Matrix Pulses
open scoped Topology ContDiff InnerProductSpace

namespace Stream
variable (F:Stream L cycleTarget)

lemma drift_core (t:ℝ) (ht:t≤0) : drift t=(16:ℝ)-2 := by
  rw [drift_center t ht]
  norm_num

lemma trajectory_regularValue (l:Fin L) (i:SelectedIndex l) (t:ℝ) :
    F.trajectory l i t=regularValue F.J (l.val+2) F.c F.q drift (F.initialPolynomial l i) t := by
  rw [trajectory,operatorValue_apply (F.A_smooth l).continuous drift_smooth.continuous
    (F.bound_nonneg l) (show (0:ℝ)≤14 by norm_num) (F.A_bound l) (fun t=>(drift_bounds t).2)]
  rw [F.A_eq l,degree_cast l]
  rfl

lemma harmonic_core (l:Fin L) (i:SelectedIndex l) {x:Space 16} (hx:squareRadius x<1) :
    F.harmonic l i x=evaluate (F.initialPolynomial l i : PolynomialSpace 16) x :=
  regularHarmonic_core (F.angular_smooth l) drift_smooth (F.bound_nonneg l) (by norm_num)
    (F.angular_bound l) (fun t=>(drift_bounds t).2) F.c_center F.q_center drift_core
    (basis l.val).toBasis (F.initialPolynomial l i) hx

lemma harmonic_smooth (l:Fin L) (i:SelectedIndex l) : ContDiff ℝ ∞ (F.harmonic l i) :=
  regularHarmonic_smooth (F.angular_smooth l) drift_smooth (F.bound_nonneg l) (by norm_num)
    (F.angular_bound l) (fun t=>(drift_bounds t).2) F.c_center F.q_center drift_core
    (basis l.val).toBasis (F.initialPolynomial l i)

lemma metric_locally_one : ∀ᶠ x:Space 16 in 𝓝 0,F.metric.coeff x=1 := by
  have he : ∀ᶠ x:Space 16 in 𝓝 0, radius x<Real.exp 0 :=
    (radius_continuous.tendsto 0).eventually (eventually_lt_nhds (by simp))
  exact he.mono (fun x hx=>rawCoefficient_euclidean F.c F.q F.J F.c_center F.q_center hx)

lemma metric_inverse (x:Space 16) (hx:x≠0) : (F.metric.coeff x)⁻¹=
    polarTensor (F.J (logRadius x)) x (F.c (logRadius x))⁻¹ (F.c (logRadius x)*F.q (logRadius x))⁻¹ := by
  have he : F.metric.coeff x=polarTensor (F.J (logRadius x)) x (F.c (logRadius x))
      (F.c (logRadius x)*F.q (logRadius x)) := by
    change rawCoefficient F.c F.q F.J x=_
    rw [rawCoefficient,ite_eq_right hx]
    ext i j
    rw [tensor_eq_rawPolar (F.J (logRadius x)) hx (fun y=>F.c (logRadius y)) (fun y=>F.q (logRadius y))]
    simp only [rawPolarEntry,polarTensor,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    ring
  rw [he,polarTensor_inverse _ (squareRadius_pos hx).ne' (F.c_pos _).ne'
    (mul_ne_zero (F.c_pos _).ne' (F.q_pos _).ne')]

lemma metric_connection (x:Space 16) (hx:x≠0) (k i j:Fin 16) :
    christoffel F.metric x k i j=normalizedConnectionCoeff (F.J (logRadius x)) x
      (F.c (logRadius x)) (F.q (logRadius x))
      (horizontalSlope mu F.q (logRadius x)) (logSlope F.q (logRadius x)) k i j := by
  apply christoffel_logProfiles F.metric (F.J (logRadius x)) hx
    (rawCoefficient_locally_fixed F.c F.q F.J F.J_local hx)
  · exact horizontalScale_hasDeriv (F.q_smooth.differentiable (by simp)) F.q_pos mu _
  · exact logSlope_hasDeriv (F.q_smooth.differentiable (by simp)) F.q_pos _
  · exact (F.c_pos _).ne'
  · exact (F.q_pos _).ne'

lemma harmonic_laplace (l:Fin L) (i:SelectedIndex l) (x:Space 16) :
    laplaceBeltrami F.metric (F.harmonic l i) x=0 := by
  apply regularHarmonic_harmonic (F.angular_smooth l) drift_smooth
    (F.bound_nonneg l) (by norm_num) (F.angular_bound l) (fun t=>(drift_bounds t).2)
    F.c_center F.q_center drift_core (basis l.val).toBasis (F.initialPolynomial l i)
    F.metric F.metric_locally_one (fun t=>(F.c_pos t).ne') (fun t=>(F.q_pos t).ne')
    (horizontalSlope mu F.q) (logSlope F.q) _ F.metric_inverse F.metric_connection x
  intro t
  convert F.drift_eq t using 1
  all_goals try with_reducible_and_instances rfl
  norm_num

lemma harmonic_growth (l:Fin L) (i:SelectedIndex l) :
    ∃C:ℝ,0≤C ∧ ∀x,|F.harmonic l i x|≤C*(1+radius x)^50000 := by
  obtain ⟨T,hT⟩:=F.trajectory_exp_growth l i
  let C := (coordinates (basis l.val).toBasis).toContinuousLinearMap
  apply synthesized_growth (basis l.val).toBasis _ 50000 (F.harmonic_smooth l i).continuous
    (D:=‖C‖) (T:=T) (norm_nonneg C)
  intro t ht
  change ‖C (regularValue F.J (l.val+2) F.c F.q drift (F.initialPolynomial l i) t)‖≤_
  rw [← F.trajectory_regularValue l i t]
  exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hT t ht) (norm_nonneg C))

lemma harmonic_member (l:Fin L) (i:SelectedIndex l) : HarmonicGrowth F.metric 50000 (F.harmonic l i) := by
  refine ⟨F.harmonic_smooth l i,F.harmonic_laplace l i,?_⟩
  obtain ⟨C,hC,h⟩:=F.harmonic_growth l i
  refine ⟨C,hC,?_⟩
  intro x
  rw [F.geometry_main.2.2.2 x]
  exact h x

lemma harmonic_independent : LinearIndependent ℝ (fun i:Sigma SelectedIndex=>F.harmonic i.1 i.2) := by
  apply independent_across_degrees (fun l:Fin L=>l.val+2) _ F.initialPolynomial
    F.initialPolynomial_independent (fun i:Sigma SelectedIndex=>F.harmonic i.1 i.2)
    (fun i x hx=>F.harmonic_core i.1 i.2 hx)
  intro l m he
  apply Fin.ext
  exact Nat.add_right_cancel he

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample
open Construction

/-- The actual complete Ricci-nonnegative manifold and the actual polynomial-
growth harmonic functions manufactured by the same globally admissible stream.
This proves every clause of the unchanged manuscript main theorem. -/
theorem main_oai : MainClaim := by
  let F := constructedStream
  refine ⟨16,50000,F.metric,by norm_num,by norm_num,by norm_num,
    F.geometry_main.1,F.ricci,F.geometry_main.2.1,F.geometry_main.2.2.1,?_,?_,?_⟩
  · exact fun i=>F.harmonic (familyEmbedding i).1 (familyEmbedding i).2
  · exact F.harmonic_independent.comp familyEmbedding familyEmbedding.injective
  · intro i
    exact F.harmonic_member (familyEmbedding i).1 (familyEmbedding i).2

end HarmonicCounterexample

end

end OAI
end

theorem solution : type_of% @OAI.HarmonicCounterexample.main_oai := @OAI.HarmonicCounterexample.main_oai
