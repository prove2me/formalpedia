-- Prove2me | solution 1 for OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T01:55:08.132511+00:00
-- url     : https://prove2.me/submissions/3c7e6869-a2ec-40c7-8d07-678953bd53c7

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
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008
import Theorems.hex_70.hex_57.Thm_OAI_HarmonicCounterexample_LinearODE_compact_inserted_physical_estimates

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Flow
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma termD_continuous (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    (x : E) (p : H) (n : ℕ) : Continuous (termD A A' x p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun s => (A p s).comp (termD A A' x p n s) +
        (A' p s).flip (term (A p) x n s)) :=
      ((hA p).clm_comp ih).add (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' p)).clm_apply (term_continuous (hA p) x n))
    apply continuous_iff_continuousAt.2
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma param_integrand_bound (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (n : ℕ) (p : H) (s : ℝ)
    (hd : ‖termD A A' x p n s‖ ≤ ‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) :
    ‖(A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)‖ ≤
      (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n := by
  have ht := term_bound (hA p) (show 0 ≤ 2*M by positivity)
    (fun s => (hb p s).trans (by linarith)) x n s
  have hn : ‖(A' p s).flip‖=‖A' p s‖ := ContinuousLinearMap.opNorm_flip _
  calc
    _ ≤ ‖(A p s).comp (termD A A' x p n s)‖ +
      ‖(A' p s).flip (term (A p) x n s)‖ := norm_add_le _ _
    _ ≤ ‖A p s‖*‖termD A A' x p n s‖ + ‖(A' p s).flip‖*‖term (A p) x n s‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ M*(‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) +
      M*(‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) := by
        rw [hn]
        exact add_le_add (mul_le_mul (hb p s) hd (norm_nonneg _) hM)
          (mul_le_mul (hb' p s) ht (norm_nonneg _) hM)
    _ = _ := by rw [pow_succ]; ring

lemma termD_bound (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (n : ℕ) (t : ℝ) :
    ‖termD A A' x p n t‖ ≤ ‖x‖*(2*M)^n*|t|^n/(n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [termD]
  | succ n ih =>
    have hc : Continuous (fun s => (A p s).comp (termD A A' x p n s) +
        (A' p s).flip (term (A p) x n s)) :=
      ((hA p).clm_comp (termD_continuous A A' hA hA' x p n)).add
        (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' p)).clm_apply (term_continuous (hA p) x n))
    change ‖∫ s in (0:ℝ)..t,_‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc 0 t,
          ‖(A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc 0 t,(‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n := by
        apply integral_mono_ae (hc.intervalIntegrable 0 t).def'.norm
          ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t).def'
        exact Filter.Eventually.of_forall (fun s => param_integrand_bound A A' hA hM hb hb' x n p s (ih s))
      _ = _ := by
        rw [integral_const_mul]
        have hi := integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hi
        rw [hi,Nat.factorial_succ]
        push_cast
        field_simp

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
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma termD_summable (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (t : ℝ) : Summable (fun n => termD A A' x p n t) := by
  have hs := (Real.summable_pow_div_factorial (2*M*|t|)).mul_left ‖x‖
  apply hs.of_norm_bounded
  intro n
  simpa only [mul_pow,mul_div_assoc,mul_assoc] using termD_bound A A' hA hA' hM hb hb' x p n t

omit [CompleteSpace E] in
lemma flowD_initial (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p : H) : flowD A A' x p 0=0 := by
  unfold flowD
  have hz : ∀ n,termD A A' x p n 0=0 := by
    intro n
    cases n <;> simp [termD]
  simp only [hz,tsum_zero]

/-- The derivative in the actual control parameter satisfies the actual
variational ODE, with zero initial value. -/
theorem flowD_hasDerivAt (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (t : ℝ) :
    HasDerivAt (flowD A A' x p)
      ((A p t).comp (flowD A A' x p t)+(A' p t).flip (flow (A p) x t)) t := by
  let R : ℝ := |t|+1
  have hR : 0 < R := by dsimp [R] <;> positivity
  let F : ℕ → ℝ → H →L[ℝ] E := fun n s =>
    (A p s).comp (termD A A' x p n s)+(A' p s).flip (term (A p) x n s)
  have hFc (n : ℕ) : Continuous (F n) :=
    ((hA p).clm_comp (termD_continuous A A' hA hA' x p n)).add
      (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' p)).clm_apply
        (term_continuous (hA p) x n))
  have hf (n : ℕ) (s : ℝ) : HasDerivAt (termD A A' x p (n+1)) (F n s) s :=
    intervalIntegral.integral_hasDerivAt_right ((hFc n).intervalIntegrable 0 s)
      (hFc n).stronglyMeasurable.stronglyMeasurableAtFilter (hFc n).continuousAt
  have hu : Summable (fun n : ℕ => (‖x‖*(2*M))*(2*M*R)^n/(n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (2*M*R)).mul_left (‖x‖*(2*M))
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (-R) R) :
      ‖F n s‖ ≤ (‖x‖*(2*M))*(2*M*R)^n/(n.factorial:ℝ) := by
    have ha : |s| ≤ R := abs_le.2 ⟨hs.1.le,hs.2.le⟩
    calc
      _ ≤ (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n :=
        param_integrand_bound A A' hA hM hb hb' x n p s
          (termD_bound A A' hA hA' hM hb hb' x p n s)
      _ ≤ (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*R^n := by gcongr
      _ = _ := by simp only [pow_succ,mul_pow] <;> ring
  have hzero : Summable (fun n => termD A A' x p (n+1) 0) := by
    simp only [termD,intervalIntegral.integral_same]
    exact summable_zero
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self t,neg_abs_le t]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => hf n s) hbound
    (show (0:ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith) hzero ht
  have he : flowD A A' x p = fun s => ∑' n,termD A A' x p (n+1) s := by
    funext s
    have h := (termD_summable A A' hA hA' hM hb hb' x p s).tsum_eq_zero_add
    simpa only [flowD,termD,zero_add] using h
  rw [← he] at hd
  have hp := ((ContinuousLinearMap.compL ℝ H E E) (A p t)).map_tsum
    (termD_summable A A' hA hA' hM hb hb' x p t)
  have hq := (A' p t).flip.map_tsum (term_summable (hA p) hM (hb p) x t)
  have hs₁ := ((ContinuousLinearMap.compL ℝ H E E) (A p t)).summable
    (termD_summable A A' hA hA' hM hb hb' x p t)
  have hs₂ := (A' p t).flip.summable (term_summable (hA p) hM (hb p) x t)
  apply hd.congr_deriv
  symm
  change (A p t).comp (∑' n,termD A A' x p n t)+(A' p t).flip (∑' n,term (A p) x n t) = _
  simp only [ContinuousLinearMap.compL_apply] at hp
  rw [hp,hq]
  exact (hs₁.tsum_add hs₂).symm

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
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Inversion is differentiated only at a genuinely invertible value operator. -/
lemma clm_inverse_fderiv {V : H → E →L[ℝ] E} {V' : H →L[ℝ] E →L[ℝ] E} {p : H}
    (hV : IsUnit (V p)) (hD : HasFDerivAt V V' p) :
    HasFDerivAt (fun q => Ring.inverse (V q))
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (Ring.inverse (V p)) (Ring.inverse (V p))).comp V') p := by
  obtain ⟨v,hv⟩ := hV
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑v⁻¹) (↑v⁻¹)) (V p) :=
    hv ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) v
  simpa only [Function.comp_def,← hv,Ring.inverse_unit] using hf.comp p hD

/-- The actual slope has a genuine parameter derivative, without a prior bound
on that derivative. The two inputs are the actual variational value jets. -/
lemma slope_parameter_deriv {V W : H → E →L[ℝ] E}
    {V' W' : H →L[ℝ] E →L[ℝ] E} {p : H}
    (hV : IsUnit (V p)) (hVD : HasFDerivAt V V' p) (hWD : HasFDerivAt W W' p) :
    HasFDerivAt (fun q => W q * Ring.inverse (V q))
      ((ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) 1 (Ring.inverse (V p))).comp W' -
       (ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
         (W p * Ring.inverse (V p)) (Ring.inverse (V p))).comp V') p := by
  have hd := hWD.mul' (clm_inverse_fderiv hV hVD)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro h
  change W p * (-(Ring.inverse (V p) * V' h * Ring.inverse (V p))) +
    W' h * Ring.inverse (V p) =
      1 * W' h * Ring.inverse (V p) -
        (W p * Ring.inverse (V p)) * V' h * Ring.inverse (V p)
  simp only [one_mul,mul_neg,mul_assoc]
  abel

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
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

lemma ring_inverse_deriv {Y : ℝ → R} {Y' : R} {t : ℝ}
    (hy : IsUnit (Y t)) (hd : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => Ring.inverse (Y s))
      (-(Ring.inverse (Y t)*Y'*Ring.inverse (Y t))) t := by
  obtain ⟨u,hu⟩ := hy
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (↑u⁻¹) (↑u⁻¹)) (Y t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  simpa only [Function.comp_def,neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    ← hu,Ring.inverse_unit] using hf.comp_hasDerivAt t hd

/-- Genuine time evolution of the logarithmic derivative of a variational
value solution. This is applied to the already constructed actual first jet. -/
theorem variation_slope_deriv (A P Y U V A₁ p : ℝ → R) {t : ℝ}
    (hY : HasDerivAt Y (P t*Y t) t)
    (hP : HasDerivAt P (A t-p t*P t-P t*P t) t)
    (hU : HasDerivAt U (V t) t)
    (hV : HasDerivAt V (A₁ t*Y t+A t*U t-p t*V t) t)
    (hy : IsUnit (Y t)) :
    HasDerivAt (fun s => (V s-P s*U s)*Ring.inverse (Y s))
      (A₁ t-p t*((V t-P t*U t)*Ring.inverse (Y t))-
        P t*((V t-P t*U t)*Ring.inverse (Y t))-
        ((V t-P t*U t)*Ring.inverse (Y t))*P t) t := by
  have hd := (hV.sub (hP.mul hU)).mul (ring_inverse_deriv hy hY)
  have hi : Y t*Ring.inverse (Y t)=1 := Ring.mul_inverse_cancel _ hy
  have he : ((A₁ t*Y t+A t*U t-p t*V t)-
      ((A t-p t*P t-P t*P t)*U t+P t*V t))*Ring.inverse (Y t)+
      (V t-P t*U t)*(-(Ring.inverse (Y t)*(P t*Y t)*Ring.inverse (Y t))) =
      A₁ t-p t*((V t-P t*U t)*Ring.inverse (Y t))-
        P t*((V t-P t*U t)*Ring.inverse (Y t))-
        ((V t-P t*U t)*Ring.inverse (Y t))*P t := by
    simp only [sub_mul,add_mul,mul_sub,mul_neg,mul_assoc,hi,mul_one]
    noncomm_ring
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
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_1
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_1_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_1
omit [CompleteSpace E] in
lemma slopeJet_apply (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p h : H) (t : ℝ) :
    slopeJet A b B' l p t h =
      (velocityJet A b B' l p t h-slope (A p) b l t*valueJet A b B' l p t h)*
        Ring.inverse (operatorValue (A p) b l t) := by
  simp only [slopeJet,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply,one_mul,sub_mul]

/-- The actual center-regular parameter jet evolves by the damped Riccati
variational equation. There is no assumed bound on this jet. -/
theorem slopeJet_hasDerivAt
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hb : Continuous b) (hB' : ∀ p,Continuous (B' p))
    (hBeval : ∀ p t h v,B' p t h v=(0,A' p t h*v.1))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ p t,‖block (leftAction (A p)) b t‖ ≤ M) (hnB' : ∀ p t,‖B' p t‖ ≤ M)
    (hnA : ∀ p t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (l : ℝ) (p h : H) (t : ℝ) (hV : IsUnit (operatorValue (A p) b l t)) :
    HasDerivAt (fun s => slopeJet A b B' l p s h)
      (A' p t h-b t • slopeJet A b B' l p t h-
        slope (A p) b l t*slopeJet A b B' l p t h-
        slopeJet A b B' l p t h*slope (A p) b l t) t := by
  have hj := (flowD_hasDerivAt (fun q => block (leftAction (A q)) b) B'
    (fun q => block_continuous (leftAction_continuous (hA q)) hb) hB' hM hnB hnB'
    ((1:E →L[ℝ] E),l • (1:E →L[ℝ] E)) p t).clm_apply (hasDerivAt_const t h)
  have hu : HasDerivAt (fun s => valueJet A b B' l p s h) (velocityJet A b B' l p t h) t := by
    have hh := (ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hj
    simpa [Function.comp_def,valueJet,velocityJet,phaseJet,block_apply,hBeval] using hh
  have hv : HasDerivAt (fun s => velocityJet A b B' l p s h)
      (A' p t h*operatorValue (A p) b l t+A p t*valueJet A b B' l p t h-
        b t • velocityJet A b B' l p t h) t := by
    have hh := (ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hj
    have he : A' p t h*operatorValue (A p) b l t+
        A p t*valueJet A b B' l p t h-b t • velocityJet A b B' l p t h =
        (A p t*valueJet A b B' l p t h-b t • velocityJet A b B' l p t h)+
          A' p t h*operatorValue (A p) b l t := by abel
    rw [he]
    simpa [Function.comp_def,valueJet,velocityJet,phaseJet,operatorValue,value,phase,block_apply,hBeval,leftAction,ContinuousLinearMap.mul_def,ContinuousLinearMap.one_def] using hh
  have hy := operatorValue_deriv (hA p) hb hMA hMb (hnA p) hnb l t
  have he : slope (A p) b l t*operatorValue (A p) b l t=operatorVelocity (A p) b l t := by
    simp only [slope,mul_assoc,Ring.inverse_mul_cancel _ hV,mul_one]
  rw [← he] at hy
  have hp := slope_deriv (hA p) hb hMA hMb (hnA p) hnb l t hV
  have hh := variation_slope_deriv (A p) (slope (A p) b l) (operatorValue (A p) b l)
    (fun s => valueJet A b B' l p s h) (fun s => velocityJet A b B' l p s h)
    (fun s => A' p s h) (fun s => b s • (1:E →L[ℝ] E)) hy
    (by simpa only [smul_mul_assoc,one_mul] using hp) hu
    (by simpa only [smul_mul_assoc,one_mul] using hv) hV
  simpa only [← slopeJet_apply,smul_mul_assoc,one_mul] using hh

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
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace E] in
lemma termD_frozen (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p q : H) (n : ℕ) (t : ℝ) :
    termD (fun _ : H => A p) (fun _ : H => A' p) x q n t=termD A A' x p n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [termD,ih]

omit [CompleteSpace E] in
lemma flowD_frozen (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p q : H) (t : ℝ) :
    flowD (fun _ : H => A p) (fun _ : H => A' p) x q t=flowD A A' x p t := by
  simp only [flowD,termD_frozen]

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
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_2
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_2_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_2
omit [CompleteSpace E] in
lemma slopeJet_frozen (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p q : H) (t : ℝ) :
    slopeJet (fun _ : H => A p) b (fun _ : H => B' p) l q t=slopeJet A b B' l p t := by
  have he := flowD_frozen (fun q => block (leftAction (A q)) b) B' (1,l • 1) p q t
  simp only [slopeJet,valueJet,velocityJet,phaseJet]
  rw [he]

/-- Actual directional slope jets need bounds only at the current parameter.
This avoids imposing nonexistent global bounds on the full control parameter
space outside the admissible ball. -/
theorem slopeJet_hasDerivAt_pointwise
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) (p h : H)
    (hA : Continuous (A p)) (hb : Continuous b) (hB' : Continuous (B' p))
    (hBeval : ∀ t z v,B' p t z v=(0,A' p t z*v.1))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ t,‖block (leftAction (A p)) b t‖ ≤ M) (hnB' : ∀ t,‖B' p t‖ ≤ M)
    (hnA : ∀ t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (l : ℝ) (t : ℝ) (hV : IsUnit (operatorValue (A p) b l t)) :
    HasDerivAt (fun s => slopeJet A b B' l p s h)
      (A' p t h-b t • slopeJet A b B' l p t h-
        slope (A p) b l t*slopeJet A b B' l p t h-
        slopeJet A b B' l p t h*slope (A p) b l t) t := by
  simpa only [slopeJet_frozen] using slopeJet_hasDerivAt
    (fun _ : H => A p) b (fun _ : H => B' p) (fun _ : H => A' p)
    (fun _ => hA) hb (fun _ => hB') (fun _ => hBeval) hM hMA hMb
    (fun _ => hnB) (fun _ => hnB') (fun _ => hnA) hnb l p h t hV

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
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma termD_continuous_at_parameter (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) {p : H}
    (hA : Continuous (A p)) (hA' : Continuous (A' p))
    (x : E) (n : ℕ) : Continuous (termD A A' x p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun s => (A p s).comp (termD A A' x p n s)+
        (A' p s).flip (term (A p) x n s)) :=
      (hA.clm_comp ih).add (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp hA').clm_apply
        (term_continuous hA x n))
    exact continuous_iff_continuousAt.2 fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma param_integrand_bound_at_parameter (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    {p : H} (hA : Continuous (A p)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s,‖A p s‖ ≤ M) (hb' : ∀ s,‖A' p s‖ ≤ M)
    (x : E) (n : ℕ) (s : ℝ)
    (hd : ‖termD A A' x p n s‖ ≤ ‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) :
    ‖(A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)‖ ≤
      (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n := by
  have ht := term_bound hA (show 0 ≤ 2*M by positivity)
    (fun s => (hb s).trans (by linarith)) x n s
  have hn : ‖(A' p s).flip‖=‖A' p s‖ := ContinuousLinearMap.opNorm_flip _
  calc
    _ ≤ ‖(A p s).comp (termD A A' x p n s)‖ +
      ‖(A' p s).flip (term (A p) x n s)‖ := norm_add_le _ _
    _ ≤ ‖A p s‖*‖termD A A' x p n s‖ + ‖(A' p s).flip‖*‖term (A p) x n s‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ M*(‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) +
      M*(‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) := by
        rw [hn]
        exact add_le_add (mul_le_mul (hb s) hd (norm_nonneg _) hM)
          (mul_le_mul (hb' s) ht (norm_nonneg _) hM)
    _ = _ := by rw [pow_succ]; ring

lemma termD_bound_at_parameter (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    {p : H} (hA : Continuous (A p)) (hA' : Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s,‖A p s‖ ≤ M) (hb' : ∀ s,‖A' p s‖ ≤ M)
    (x : E) (n : ℕ) (t : ℝ) :
    ‖termD A A' x p n t‖ ≤ ‖x‖*(2*M)^n*|t|^n/(n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [termD]
  | succ n ih =>
    have hc : Continuous (fun s => (A p s).comp (termD A A' x p n s) +
        (A' p s).flip (term (A p) x n s)) :=
      (hA.clm_comp (termD_continuous_at_parameter A A' hA hA' x n)).add
        (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp hA').clm_apply (term_continuous hA x n))
    change ‖∫ s in (0:ℝ)..t,_‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc 0 t,
          ‖(A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc 0 t,(‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n := by
        apply integral_mono_ae (hc.intervalIntegrable 0 t).def'.norm
          ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t).def'
        exact Filter.Eventually.of_forall (fun s => param_integrand_bound_at_parameter A A' hA hM hb hb' x n s (ih s))
      _ = _ := by
        rw [integral_const_mul]
        have hi := integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hi
        rw [hi,Nat.factorial_succ]
        push_cast
        field_simp


/-- Local-parameter differentiation of actual Peano--Baker iterates. The
coefficient bounds are only required on the genuine admissible parameter set. -/
lemma term_hasFDerivAt_parameter_on (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) {S : Set H} (hS : IsOpen S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hA' : ∀ p ∈ S,Continuous (A' p))
    (hdA : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => A q t) (A' p t) p)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p ∈ S,∀ s,‖A p s‖ ≤ M)
    (hb' : ∀ p ∈ S,∀ s,‖A' p s‖ ≤ M)
    (x : E) (n : ℕ) {p : H} (hp : p ∈ S) (t : ℝ) :
    HasFDerivAt (fun q => term (A q) x n t) (termD A A' x p n t) p := by
  induction n generalizing p t with
  | zero => exact hasFDerivAt_const x p
  | succ n ih =>
    have hc (q : H) (hq : q ∈ S) : Continuous (fun s => A q s (term (A q) x n s)) :=
      (hA q hq).clm_apply (term_continuous (hA q hq) x n)
    have hd (q : H) (hq : q ∈ S) : Continuous (fun s =>
        (A q s).comp (termD A A' x q n s)+(A' q s).flip (term (A q) x n s)) :=
      ((hA q hq).clm_comp (termD_continuous_at_parameter A A' (hA q hq) (hA' q hq) x n)).add
        (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' q hq)).clm_apply
          (term_continuous (hA q hq) x n))
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' (s := S)
      (bound := fun s => (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n)
      (hS.mem_nhds hp) (Filter.Eventually.mono (hS.mem_nhds hp) fun q hq => (hc q hq).aestronglyMeasurable)
      ((hc p hp).intervalIntegrable 0 t) (hd p hp).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s q hq =>
        param_integrand_bound_at_parameter A A' (hA q hq) hM (hb q hq) (hb' q hq) x n s
          (termD_bound_at_parameter A A' (hA q hq) (hA' q hq) hM (hb q hq) (hb' q hq) x n s)))
      ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t)
      (Filter.Eventually.of_forall (fun s q hq => (hdA q hq s).clm_apply (ih hq s)))

/-- The actual flow is C1-differentiable on an admissible open connected ball;
no uniformity over inadmissible or arbitrarily large control parameters occurs. -/
theorem flow_hasFDerivAt_parameter_on (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) {S : Set H}
    (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hA' : ∀ p ∈ S,Continuous (A' p))
    (hdA : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => A q t) (A' p t) p)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p ∈ S,∀ s,‖A p s‖ ≤ M)
    (hb' : ∀ p ∈ S,∀ s,‖A' p s‖ ≤ M)
    (x : E) {p : H} (hp : p ∈ S) (t : ℝ) :
    HasFDerivAt (fun q => flow (A q) x t) (flowD A A' x p t) p := by
  unfold flow flowD
  refine hasFDerivAt_tsum_of_isPreconnected (f := fun n q => term (A q) x n t)
    (f' := fun n q => termD A A' x q n t) (x₀ := p)
    (u := fun n : ℕ => ‖x‖*(2*M)^n*|t|^n/(n.factorial:ℝ)) ?_ hS hSc ?_ ?_ hp ?_ hp
  · simpa only [mul_pow,mul_div_assoc,mul_assoc] using
      (Real.summable_pow_div_factorial (2*M*|t|)).mul_left ‖x‖
  · exact fun n q hq => term_hasFDerivAt_parameter_on A A' hS hA hA' hdA hM hb hb' x n hq t
  · exact fun n q hq => termD_bound_at_parameter A A' (hA q hq) (hA' q hq) hM
      (hb q hq) (hb' q hq) x n t
  · exact term_summable (hA p hp) hM (hb p hp) x t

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
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_4
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_4
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_4
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_4
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_4_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_4
/-- The variational slope in the quantitative estimates is the GENUINE
Frechet derivative of the actual PB slope on the admissible parameter ball.
The hypotheses only require bounds on that ball, never outside it. -/
theorem slope_hasFDerivAt_jet_on
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    {S : Set H} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hb : Continuous b) (hB' : ∀ p ∈ S,Continuous (B' p))
    (hdB : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => block (leftAction (A q)) b t) (B' p t) p)
    {M : ℝ} (hM : 0 ≤ M) (hnB : ∀ p ∈ S,∀ t,‖block (leftAction (A p)) b t‖ ≤ M)
    (hnB' : ∀ p ∈ S,∀ t,‖B' p t‖ ≤ M)
    (l : ℝ) {p : H} (hp : p ∈ S) (t : ℝ) (hV : IsUnit (operatorValue (A p) b l t)) :
    HasFDerivAt (fun q => slope (A q) b l t) (slopeJet A b B' l p t) p := by
  have hf := flow_hasFDerivAt_parameter_on (fun q => block (leftAction (A q)) b) B'
    hS hSc (fun q hq => block_continuous (leftAction_continuous (hA q hq)) hb) hB' hdB
    hM hnB hnB' ((1 : E →L[ℝ] E),l • (1 : E →L[ℝ] E)) hp t
  have hfst := (ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp p hf
  have hsnd := (ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp p hf
  exact slope_parameter_deriv (V := fun q => operatorValue (A q) b l t)
    (W := fun q => operatorVelocity (A q) b l t) hV hfst hsnd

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
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Taylor
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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

namespace HarmonicCounterexample.PulseTaylor

/-- Two applications of the mean value theorem, retaining the derivative
remainder needed for C1 control of a slow pulse. -/
theorem quadratic_remainder {f f' f'' : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc (1/2:ℝ) (3/2),HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (1/2:ℝ) (3/2),HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Icc (1/2:ℝ) (3/2),|f'' x| ≤ C) :
    ∀ q ∈ Icc (1/2:ℝ) (3/2),
      |f q-f 1-(q-1)*f' 1| ≤ C*(q-1)^2 ∧ |f' q-f' 1| ≤ C*|q-1| := by
  intro q hq
  have h1 : (1:ℝ) ∈ Icc (1/2:ℝ) (3/2) := by norm_num
  have hder (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/2)) :
      |f' x-f' 1| ≤ C*|x-1| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (1/2:ℝ) (3/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => (hf' y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy) h1 hx
  refine ⟨?_,hder q hq⟩
  let g : ℝ → ℝ := fun x => f x-f 1-(x-1)*f' 1
  have hsub : uIcc (1:ℝ) q ⊆ Icc (1/2:ℝ) (3/2) := uIcc_subset_Icc h1 hq
  have hd (x : ℝ) (hx : x ∈ uIcc (1:ℝ) q) : HasDerivAt g (f' x-f' 1) x := by
    simpa only [g,Pi.sub_apply,id_eq,one_mul] using
      ((hf x (hsub hx)).sub_const (f 1)).fun_sub (((hasDerivAt_id x).sub_const 1).mul_const (f' 1))
  have hdist (x : ℝ) (hx : x ∈ uIcc (1:ℝ) q) : |x-1| ≤ |q-1| := by
    rw [mem_uIcc] at hx
    rcases hx with hx|hx
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-1),abs_of_nonneg (by linarith : 0 ≤ q-1)]
      linarith
    · rw [abs_of_nonpos (by linarith : x-1 ≤ 0),abs_of_nonpos (by linarith : q-1 ≤ 0)]
      linarith
  have hh := (convex_uIcc (1:ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => show ‖f' x-f' 1‖ ≤ C*|q-1| from
      (hder x (hsub hx)).trans (mul_le_mul_of_nonneg_left (hdist x hx) hC))
    (left_mem_uIcc) (right_mem_uIcc)
  have habs : |q-1| * |q-1|=(q-1)^2 := by rw [← sq, sq_abs]
  simpa only [g,sub_self,zero_mul,sub_zero,Real.norm_eq_abs,mul_assoc,habs] using hh

/-- The scalar power appearing in the genuine Berger angular operator has a
uniform quadratic value remainder AND a uniform linear derivative remainder. -/
theorem rpow_remainder (r : ℝ) : ∃ C : ℝ,0 ≤ C ∧
    ∀ q ∈ Icc (1/2:ℝ) (3/2),
      |q^r-1-r*(q-1)| ≤ C*(q-1)^2 ∧
      |r*q^(r-1)-r| ≤ C*|q-1| := by
  have hc : ContinuousOn (fun x : ℝ => r*(r-1)*x^(r-2)) (Icc (1/2:ℝ) (3/2)) := by
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun x hx => Or.inl (by change x ≠ 0; linarith [hx.1]))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hf (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/2)) :
      HasDerivAt (fun q : ℝ => q^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  have hd (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/2)) :
      HasDerivAt (fun q : ℝ => r*q^(r-1)) (r*(r-1)*x^(r-2)) x := by
    have hh := (Real.hasDerivAt_rpow_const (p := r-1) (Or.inl (by linarith [hx.1] : x ≠ 0))).const_mul r
    simpa only [sub_sub,show (1+1:ℝ)=2 by norm_num,mul_assoc] using hh
  have hh := quadratic_remainder hC hf hd
    (fun x hx => (hB x hx).trans (le_max_left _ _))
  refine ⟨C,hC,fun q hq => ?_⟩
  simpa only [Real.one_rpow,mul_one,mul_comm (q-1) r] using hh q hq

end HarmonicCounterexample.PulseTaylor

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.PulseTaylor
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma angular_hasDerivAt (r : ℝ) (b D : E) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (angular r b D) (angularD r b D q) q := by
  have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hq)
  have h2 := Real.hasDerivAt_rpow_const (p := r-1) (Or.inl hq)
  have hh := (h1.smul_const b).fun_add ((h1.fun_sub h2).smul_const D)
  change HasDerivAt (fun y : ℝ => y^r • b+(y^r-y^(r-1)) • D) _ q
  simpa only [angularD,sub_sub,show (1+1:ℝ)=2 by norm_num] using hh

/-- Genuine uniform C1 Taylor control of the angular operator, rather than
an endpoint assertion or a formal Taylor expansion taken as an axiom. -/
theorem angular_remainder (r : ℝ) (b D : E) : ∃ C : ℝ,0 ≤ C ∧
    ∀ q ∈ Icc (1/2:ℝ) (3/2),
      ‖angular r b D q-b-(q-1) • (r • b+D)‖ ≤ C*(q-1)^2 ∧
      ‖angularD r b D q-(r • b+D)‖ ≤ C*|q-1| := by
  obtain ⟨C₁,hC₁,h₁⟩ := rpow_remainder r
  obtain ⟨C₂,hC₂,h₂⟩ := rpow_remainder (r-1)
  let C := C₁*‖b‖+(C₁+C₂)*‖D‖
  refine ⟨C,by dsimp [C] <;> positivity,?_⟩
  intro q hq
  have hv1 := (h₁ q hq).1
  have hv2 := (h₂ q hq).1
  have hd1 := (h₁ q hq).2
  have hd2 := (h₂ q hq).2
  have value_eq : angular r b D q-b-(q-1) • (r • b+D) =
      (q^r-1-r*(q-1)) • b+
        ((q^r-1-r*(q-1))-(q^(r-1)-1-(r-1)*(q-1))) • D := by
    dsimp [angular]
    module
  have deriv_eq : angularD r b D q-(r • b+D) =
      (r*q^(r-1)-r) • b+
        ((r*q^(r-1)-r)-((r-1)*q^((r-1)-1)-(r-1))) • D := by
    rw [show (r-1)-1=r-2 by ring]
    dsimp [angularD]
    module
  constructor
  · rw [value_eq]
    calc
      _ ≤ ‖(q^r-1-r*(q-1)) • b‖+
          ‖((q^r-1-r*(q-1))-(q^(r-1)-1-(r-1)*(q-1))) • D‖ := norm_add_le _ _
      _ ≤ (C₁*(q-1)^2)*‖b‖+((C₁+C₂)*(q-1)^2)*‖D‖ := by
        simp only [norm_smul,Real.norm_eq_abs]
        have hs := (abs_sub _ _).trans (add_le_add hv1 hv2)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hv1 (norm_nonneg b)
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg D)
          nlinarith
      _ = C*(q-1)^2 := by dsimp [C] <;> ring
  · rw [deriv_eq]
    calc
      _ ≤ ‖(r*q^(r-1)-r) • b‖+
          ‖((r*q^(r-1)-r)-((r-1)*q^((r-1)-1)-(r-1))) • D‖ := norm_add_le _ _
      _ ≤ (C₁*|q-1|)*‖b‖+((C₁+C₂)*|q-1|)*‖D‖ := by
        simp only [norm_smul,Real.norm_eq_abs]
        have hs := (abs_sub _ _).trans (add_le_add hd1 hd2)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hd1 (norm_nonneg b)
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg D)
          nlinarith
      _ = C*|q-1| := by dsimp [C]; ring

end HarmonicCounterexample.PulseTaylor

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SmoothWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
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

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set Filter
open scoped Topology BigOperators

lemma packet_intervals_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Icc (2*(i:ℝ)+1) (2*(i:ℝ)+2)) (Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2)) := by
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [hi.2,hj.1]
  · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [hj.2,hi.1]

/-- The selector is independent of every word amplitude and parameter. It may
jump only outside the active pulse support; no derivative of it is taken. -/
theorem exists_packet_selector (n : ℕ) [NeZero n] :
    ∃ d : ℝ → Fin n,∀ t i,i ≠ d t → bump i t=0 ∧ deriv (bump i) t=0 := by
  classical
  have hex (t : ℝ) : ∃ j : Fin n,∀ i : Fin n,i ≠ j → bump i t=0 ∧ deriv (bump i) t=0 := by
    by_cases ht : ∃ j : Fin n,t ∈ Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2)
    · obtain ⟨j,hj⟩ := ht
      refine ⟨j,fun i hij => packet_zero_off_interval ?_⟩
      intro hi
      exact (Set.disjoint_left.1 (packet_intervals_disjoint (Fin.val_injective.ne hij))) hi hj
    · refine ⟨⟨0,NeZero.pos n⟩,fun i _ => packet_zero_off_interval ?_⟩
      exact fun hi => ht ⟨i,hi⟩
  choose d hd using hex
  exact ⟨d,hd⟩

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma packetCoefficient_smooth (a : Fin n → ℝ) (X : Fin n → A) :
    ContDiff ℝ ∞ (packetCoefficient a X) := by
  apply ContDiff.sum
  intro j _
  exact (contDiff_const.mul (bump_smooth j)).smul contDiff_const

lemma packetCoefficient_end (a : Fin n → ℝ) (X : Fin n → A) :
    packetCoefficient a X (duration n)=0 := by
  unfold packetCoefficient
  apply Finset.sum_eq_zero
  intro j _
  have hj : (j:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  rw [bump_zero_after (by dsimp [duration];linarith : 2*(j:ℝ)+2 < duration n),mul_zero,zero_smul]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {n : ℕ} {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma packetCoefficient_hasFDerivAt (a : Fin n → H → ℝ) (X : Fin n → A)
    (a' : Fin n → H →L[ℝ] ℝ) {x : H} (ha : ∀ j,HasFDerivAt (a j) (a' j) x) (t : ℝ) :
    HasFDerivAt (fun y => packetCoefficient (fun j => a j y) X t)
      (∑ j,(a' j).smulRight (bump j t • X j)) x := by
  have hh := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (ha j).smul_const (bump j t • X j))
  simpa only [packetCoefficient,mul_smul] using hh

lemma packetCoefficient_jet_apply (a' : Fin n → H →L[ℝ] ℝ) (X : Fin n → A) (t : ℝ) (h : H) :
    (∑ j,(a' j).smulRight (bump j t • X j)) h=packetCoefficient (fun j => a' j h) X t := by
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_smul,packetCoefficient]

lemma unitPacketCoefficient_smooth (a : Fin n → ℝ) (X : Fin n → A) :
    ContDiff ℝ ∞ (unitPacketCoefficient a X) :=
  contDiff_const.smul ((packetCoefficient_smooth a X).comp (contDiff_const.mul contDiff_id))

lemma unitPacketCoefficient_end (a : Fin n → ℝ) (X : Fin n → A) :
    unitPacketCoefficient a X 1=0 := by
  simp only [unitPacketCoefficient,mul_one,packetCoefficient_end,smul_zero]

lemma unitPacketCoefficient_hasFDerivAt (a : Fin n → H → ℝ) (X : Fin n → A)
    (a' : Fin n → H →L[ℝ] ℝ) {x : H} (ha : ∀ j,HasFDerivAt (a j) (a' j) x) (t : ℝ) :
    HasFDerivAt (fun y => unitPacketCoefficient (fun j => a j y) X t)
      (duration n • (∑ j,(a' j).smulRight (bump j (duration n*t) • X j))) x :=
  (packetCoefficient_hasFDerivAt a X a' ha (duration n*t)).const_smul (duration n)

lemma unitPacketCoefficient_jet_apply (a' : Fin n → H →L[ℝ] ℝ) (X : Fin n → A) (t : ℝ) (h : H) :
    (duration n • (∑ j,(a' j).smulRight (bump j (duration n*t) • X j))) h=
      unitPacketCoefficient (fun j => a' j h) X t := by
  simp only [smul_apply,packetCoefficient_jet_apply,unitPacketCoefficient]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Transmission
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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

/-- A fixed coordinate norm constant, chosen independently of the pulse,
its duration, its history and its parameters. -/
theorem orthogonalMatrix_norm_bound (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ,0 < C ∧ ∀ T : E →L[ℝ] E,‖T‖ ≤ C*‖orthogonalMatrix b T‖ := by
  obtain ⟨C,hC,h⟩ := (orthogonalMatrix b).toLinearMap.injective_iff_antilipschitz.1
    (orthogonalMatrix_injective b)
  exact ⟨C,by exact_mod_cast hC,fun T => ZeroHomClass.bound_of_antilipschitz (orthogonalMatrix b) h T⟩

lemma integrated_matrix_error_to_operator {a b C : ℝ} (hab : a ≤ b)
    (basis : OrthonormalBasis ι ℝ E)
    (hbound : ∀ T : E →L[ℝ] E,‖T‖ ≤ C*‖orthogonalMatrix basis T‖)
    {P Q : ℝ → E →L[ℝ] E} (hP : ContinuousOn P (Set.Icc a b))
    (hQ : ContinuousOn Q (Set.Icc a b)) :
    (∫ t in a..b,‖P t-Q t‖) ≤ C*(∫ t in a..b,‖orthogonalMatrix basis (P t)-orthogonalMatrix basis (Q t)‖) := by
  have hc := ((orthogonalMatrix basis).continuous.comp_continuousOn (hP.sub hQ)).norm
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  calc
    _ ≤ ∫ t in a..b,C*‖orthogonalMatrix basis (P t-Q t)‖ :=
      intervalIntegral.integral_mono_on hab ((hP.sub hQ).norm.intervalIntegrable_of_Icc hab)
        (hi.const_mul C) (fun t _ => hbound (P t-Q t))
    _ = C*(∫ t in a..b,‖orthogonalMatrix basis (P t)-orthogonalMatrix basis (Q t)‖) := by
      rw [intervalIntegral.integral_const_mul]
      simp only [map_sub]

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
open Set
open scoped InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_9
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_9
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_9_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_9
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_9_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_9
/-- The regular Riccati value and its entire Frechet jet are continuous in
physical time on the actual nonnegative half-line. Invertibility is produced
from positivity, not assumed as an analytic bridge. -/
theorem actual_slope_jet_continuousOn
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) (p : H)
    (hA : Continuous (A p)) (hb : Continuous b) (hB' : Continuous (B' p))
    (hBeval : ∀ t z v,B' p t z v=(0,A' p t z*v.1))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ t,‖block (leftAction (A p)) b t‖ ≤ M) (hnB' : ∀ t,‖B' p t‖ ≤ M)
    (hnA : ∀ t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hpos : ∀ t v,0 ≤ inner ℝ v (A p t v)) {l : ℝ} (hl : 0 < l) :
    ContinuousOn (slope (A p) b l) (Ici 0) ∧
    ContinuousOn (slopeJet A b B' l p) (Ici 0) := by
  have hu (t : ℝ) (ht : 0 ≤ t) := operatorValue_isUnit hA hb hMA hMb hnA hnb hpos hl ht
  constructor
  · intro t ht
    exact (slope_deriv hA hb hMA hMb hnA hnb l t (hu t ht)).continuousAt.continuousWithinAt
  · apply continuousOn_clm_apply.2
    intro h t ht
    exact (slopeJet_hasDerivAt_pointwise A b B' A' p h hA hb hB' hBeval
      hM hMA hMb hnB hnB' hnA hnb l t (hu t ht)).continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ H] in
/-- The normalized coefficient's first jet is the genuine parameter derivative
of the actual center-regular PB slope after slow-time rescaling. -/
theorem actual_normalized_slope_hasFDerivAt
    (A : H → ℝ → E →L[ℝ] E) (b v : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    {S : Set H} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hb : Continuous b) (hB' : ∀ p ∈ S,Continuous (B' p))
    (hdB : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => block (leftAction (A q)) b t) (B' p t) p)
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ p ∈ S,∀ t,‖block (leftAction (A p)) b t‖ ≤ M)
    (hnB' : ∀ p ∈ S,∀ t,‖B' p t‖ ≤ M)
    (hnA : ∀ p ∈ S,∀ t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hpos : ∀ p ∈ S,∀ t w,0 ≤ inner ℝ w (A p t w)) {l : ℝ} (hl : 0 < l)
    {p : H} (hp : p ∈ S) {a T u : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hu : 0 ≤ u) :
    HasFDerivAt (fun q => T • (slope (A q) b l (a+T*u)-v (a+T*u) • (1:E →L[ℝ] E)))
      (T • slopeJet A b B' l p (a+T*u)) p := by
  have ht : 0 ≤ a+T*u := add_nonneg ha (mul_nonneg hT hu)
  have hunit := operatorValue_isUnit (hA p hp) hb hMA hMb (hnA p hp) hnb (hpos p hp) hl ht
  exact ((slope_hasFDerivAt_jet_on A b B' hS hSc hA hb hB' hdB hM hnB hnB'
    l hp (a+T*u) hunit).sub_const _).const_smul T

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE

/-- The variable-coefficient Gronwall estimate in precisely the integrated
norm used for long pulses. No supremum-times-pulse-length loss occurs. -/
theorem integral_gronwall {a b c : ℝ} (hab : a ≤ b)
    (u q r : ℝ → ℝ) (hu : Continuous u) (hq : Continuous q) (hr : Continuous r)
    (hq0 : ∀ t ∈ Icc a b,0 ≤ q t) (hr0 : ∀ t ∈ Icc a b,0 ≤ r t)
    (hineq : ∀ t ∈ Icc a b,u t ≤ c+∫ s in a..t,q s*u s+r s) :
    u b ≤ (c+∫ s in a..b,r s)*Real.exp (∫ s in a..b,q s) := by
  let B := fun t => c+∫ s in a..t,q s*u s+r s
  let Q := fun t => ∫ s in a..t,q s
  have hBc : Continuous (fun s => q s*u s+r s) := (hq.mul hu).add hr
  have hB (t : ℝ) : HasDerivAt B (q t*u t+r t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hBc.intervalIntegrable a t)
      hBc.stronglyMeasurable.stronglyMeasurableAtFilter hBc.continuousAt).const_add c
  have hQ (t : ℝ) : HasDerivAt Q (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a t)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hBcont : Continuous B := continuous_iff_continuousAt.2 (fun t => (hB t).continuousAt)
  have hQcont : Continuous Q := continuous_iff_continuousAt.2 (fun t => (hQ t).continuousAt)
  let G := fun t => B t*Real.exp (-Q t)
  let G' := fun t => (q t*u t+r t-q t*B t)*Real.exp (-Q t)
  have hG (t : ℝ) : HasDerivAt G (G' t) t := by
    convert (hB t).mul (hQ t).neg.exp using 1 <;> first | rfl | dsimp [G']; ring
  have hGc : Continuous G' := ((hq.mul hu).add hr |>.sub (hq.mul hBcont)).mul (Real.continuous_exp.comp hQcont.neg)
  have hle (t : ℝ) (ht : t ∈ Icc a b) : G' t ≤ r t := by
    have hQ0 : 0 ≤ Q t := intervalIntegral.integral_nonneg ht.1
      (fun s hs => hq0 s ⟨hs.1,hs.2.trans ht.2⟩)
    have he1 : Real.exp (-Q t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hBbound : u t ≤ B t := hineq t ht
    have hqbound : q t*u t ≤ q t*B t := mul_le_mul_of_nonneg_left hBbound (hq0 t ht)
    calc
      _ ≤ r t*Real.exp (-Q t) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ r t*1 := mul_le_mul_of_nonneg_left he1 (hr0 t ht)
      _ = _ := mul_one _
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab (hGc.intervalIntegrable a b) (hr.intervalIntegrable a b) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hGc.intervalIntegrable a b)] at hi
  have he : G b ≤ c+∫ s in a..b,r s := by
    have hGa : G a=c := by simp [G,B,Q]
    rw [hGa] at hi
    linarith
  have hBfinal : B b ≤ (c+∫ s in a..b,r s)*Real.exp (Q b) := by
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (Q b)).le
    simpa only [G,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] using hm
  exact (hineq b ⟨hab,le_rfl⟩).trans hBfinal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Sharp-in-L1 stability for a genuinely differentiable Banach-valued path. -/
theorem norm_le_integrated_gronwall {a b : ℝ} (hab : a ≤ b)
    (f f' : ℝ → E) (hf : ∀ t,HasDerivAt f (f' t) t) (hfc : Continuous f')
    (q r : ℝ → ℝ) (hq : Continuous q) (hr : Continuous r)
    (hq0 : ∀ t ∈ Icc a b,0 ≤ q t) (hr0 : ∀ t ∈ Icc a b,0 ≤ r t)
    (hbound : ∀ t ∈ Icc a b,‖f' t‖ ≤ q t*‖f t‖+r t) :
    ‖f b‖ ≤ (‖f a‖+∫ s in a..b,r s)*Real.exp (∫ s in a..b,q s) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  apply integral_gronwall hab (fun t => ‖f t‖) q r hc.norm hq hr hq0 hr0
  intro t ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (hfc.intervalIntegrable a t)
  have hn : ‖f t-f a‖ ≤ ∫ s in a..t,‖f' s‖ := by
    rw [← he]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1 (hfc.norm.intervalIntegrable a t)
    (((hq.mul hc.norm).add hr).intervalIntegrable a t)
    (fun s hs => hbound s ⟨hs.1,hs.2.trans ht.2⟩)
  change (∫ s in a..t,‖f' s‖) ≤ ∫ s in a..t,q s*‖f s‖+r s at hi
  have htri := norm_add_le (f t-f a) (f a)
  rw [sub_add_cancel] at htri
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
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual Peano--Baker flow has the sharp L1 exponential bound. -/
lemma flow_norm_integral_bound {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t,‖A t‖ ≤ M) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow A x t‖ ≤ ‖x‖*Real.exp (∫ s in (0:ℝ)..t,‖A s‖) := by
  have hd := flow_hasDerivAt hA hM hbound x
  have hc : Continuous (flow A x) := continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)
  have h := norm_le_integrated_gronwall ht (flow A x) (fun s => A s (flow A x s)) hd
    (hA.clm_apply hc) (fun s => ‖A s‖) (fun _ => 0) hA.norm continuous_const
    (fun s _ => norm_nonneg _) (fun _ _ => le_rfl)
    (fun s _ => by simpa only [add_zero] using (A s).le_opNorm (flow A x s))
  simpa only [flow_initial,intervalIntegral.integral_zero,add_zero] using h

lemma norm_integral_mono_upper {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : Continuous f) {s t : ℝ} (_hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ u in (0:ℝ)..s,‖f u‖) ≤ ∫ u in (0:ℝ)..t,‖f u‖ := by
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.norm.intervalIntegrable 0 s) (hf.norm.intervalIntegrable s t)
  have hp : 0 ≤ ∫ u in s..t,‖f u‖ := intervalIntegral.integral_nonneg hst (fun _ _ => norm_nonneg _)
  linarith

/-- Actual solution stability with a length-independent L1 coefficient error.
Both solutions are constructed, not postulated, and no commutativity is used. -/
theorem flow_L1_difference {A B : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hB : Continuous B) {MA MB : ℝ} (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hAb : ∀ s,‖A s‖ ≤ MA) (hBb : ∀ s,‖B s‖ ≤ MB) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow A x t-flow B x t‖ ≤
      ‖x‖*Real.exp ((∫ s in (0:ℝ)..t,‖A s‖)+(∫ s in (0:ℝ)..t,‖B s‖)) *
        (∫ s in (0:ℝ)..t,‖A s-B s‖) := by
  let c := ‖x‖*Real.exp (∫ s in (0:ℝ)..t,‖B s‖)
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hAd := flow_hasDerivAt hA hMA hAb x
  have hBd := flow_hasDerivAt hB hMB hBb x
  have hAc := continuous_iff_continuousAt.2 (fun s => (hAd s).continuousAt)
  have hBc := continuous_iff_continuousAt.2 (fun s => (hBd s).continuousAt)
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖flow B x s‖ ≤ c := by
    apply (flow_norm_integral_bound hB hMB hBb x hs.1).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (norm_integral_mono_upper hB hs.1 hs.2)) (norm_nonneg _)
  have h := norm_le_integrated_gronwall ht (fun s => flow A x s-flow B x s)
    (fun s => A s (flow A x s)-B s (flow B x s))
    (fun s => (hAd s).fun_sub (hBd s)) ((hA.clm_apply hAc).sub (hB.clm_apply hBc))
    (fun s => ‖A s‖) (fun s => ‖A s-B s‖*c) hA.norm ((hA.sub hB).norm.mul continuous_const)
    (fun _ _ => norm_nonneg _) (fun _ _ => mul_nonneg (norm_nonneg _) hc0) (fun s hs => by
      have he : A s (flow A x s)-B s (flow B x s) =
          A s (flow A x s-flow B x s)+(A s-B s) (flow B x s) := by
        simp only [map_sub,sub_apply]; abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add ((A s).le_opNorm _)
        (((A s-B s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hbound s hs) (norm_nonneg _)))))
  simp only [flow_initial,sub_self,norm_zero,zero_add,intervalIntegral.integral_mul_const] at h
  apply h.trans_eq
  dsimp [c]
  rw [Real.exp_add]
  ring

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace E] in
lemma jetBlock_apply (A : E →L[ℝ] E) (A' : H →L[ℝ] E →L[ℝ] E) (v : E×(H →L[ℝ] E)) :
    jetBlock A A' v = (A v.1,A.comp v.2+A'.flip v.1) := rfl

omit [CompleteSpace E] in
lemma jetBlock_continuous (A : ℝ → E →L[ℝ] E)
    (A' : ℝ → H →L[ℝ] E →L[ℝ] E) (hA : Continuous A) (hA' : Continuous A') :
    Continuous (fun t => jetBlock (A t) (A' t)) := by
  unfold jetBlock
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E×(H →L[ℝ] E)) (F := E) (G := H →L[ℝ] E) ℝ).continuous.comp
    ((hA.clm_comp continuous_const).prodMk
    (((ContinuousLinearMap.compL ℝ H E E).continuous.comp hA).clm_comp continuous_const |>.add
      (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp hA').clm_comp continuous_const)))

omit [CompleteSpace E] in
lemma jetBlock_norm (A : E →L[ℝ] E) (A' : H →L[ℝ] E →L[ℝ] E) :
    ‖jetBlock A A'‖ ≤ ‖A‖+‖A'‖ := by
  apply (jetBlock A A').opNorm_le_bound (M := ‖A‖+‖A'‖) (add_nonneg (norm_nonneg A) (norm_nonneg A'))
  intro v
  rw [jetBlock_apply,Prod.norm_def]
  apply max_le
  · calc
      ‖A v.1‖ ≤ ‖A‖*‖v.1‖ := A.le_opNorm _
      _ ≤ (‖A‖+‖A'‖)*‖v‖ := by
        rw [Prod.norm_def]
        exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg A')) (le_max_left _ _)
          (norm_nonneg _) (add_nonneg (norm_nonneg A) (norm_nonneg A'))
  · calc
      _ ≤ ‖A.comp v.2‖+‖A'.flip v.1‖ := norm_add_le _ _
      _ ≤ ‖A‖*‖v.2‖+‖A'‖*‖v.1‖ := by
        apply add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        simpa only [ContinuousLinearMap.opNorm_flip] using A'.flip.le_opNorm v.1
      _ ≤ (‖A‖+‖A'‖)*‖v‖ := by
        rw [Prod.norm_def,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg A'))

omit [CompleteSpace E] in
lemma jetBlock_sub (A B : E →L[ℝ] E) (A' B' : H →L[ℝ] E →L[ℝ] E) :
    jetBlock A A'-jetBlock B B'=jetBlock (A-B) (A'-B') := by
  apply ContinuousLinearMap.ext
  intro v
  change (A v.1,A.comp v.2+A'.flip v.1)-(B v.1,B.comp v.2+B'.flip v.1) = _
  rw [jetBlock_apply]
  apply Prod.ext
  · rfl
  · apply ContinuousLinearMap.ext
    intro h
    simp only [Prod.snd_sub,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,sub_apply,add_apply]
    abel

/-- The actual parameter jet is itself the actual constructed linear flow. -/
lemma flow_jet (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (t : ℝ) :
    (flow (A p) x t,flowD A A' x p t) =
      flow (fun s => jetBlock (A p s) (A' p s)) (x,0) t := by
  have hJ := jetBlock_continuous (A p) (A' p) (hA p) (hA' p)
  have hJb (s : ℝ) : ‖jetBlock (A p s) (A' p s)‖ ≤ 2*M :=
    (jetBlock_norm _ _).trans (by linarith [hb p s,hb' p s])
  have hd (s : ℝ) : HasDerivAt (fun u => (flow (A p) x u,flowD A A' x p u))
      (jetBlock (A p s) (A' p s) (flow (A p) x s,flowD A A' x p s)) s :=
    (flow_hasDerivAt (hA p) hM (hb p) x s).prodMk (flowD_hasDerivAt A A' hA hA' hM hb hb' x p s)
  have he := solution_unique (by positivity : 0 ≤ 2*M) hJb hd
    (flow_hasDerivAt hJ (by positivity) hJb (x,0)) (t₀ := 0)
    (by simp only [flow_initial,flowD_initial])
  exact congrFun he t

/-- A genuine C1-in-parameter endpoint estimate, with an L1 (not duration)
constant, for two actual coefficient families. -/
theorem flow_jet_L1_difference
    (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hB : ∀ p,Continuous (B p))
    (hA' : ∀ p,Continuous (A' p)) (hB' : ∀ p,Continuous (B' p))
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ p s,‖A p s‖ ≤ M) (hbB : ∀ p s,‖B p s‖ ≤ M)
    (hbA' : ∀ p s,‖A' p s‖ ≤ M) (hbB' : ∀ p s,‖B' p s‖ ≤ M)
    (x : E) (p : H) {t : ℝ} (ht : 0 ≤ t) :
    max ‖flow (A p) x t-flow (B p) x t‖ ‖flowD A A' x p t-flowD B B' x p t‖ ≤
      ‖x‖*Real.exp ((∫ s in (0:ℝ)..t,‖jetBlock (A p s) (A' p s)‖)+
        (∫ s in (0:ℝ)..t,‖jetBlock (B p s) (B' p s)‖)) *
        (∫ s in (0:ℝ)..t,‖jetBlock (A p s-B p s) (A' p s-B' p s)‖) := by
  have hJAb (s : ℝ) : ‖jetBlock (A p s) (A' p s)‖ ≤ 2*M :=
    (jetBlock_norm _ _).trans (by linarith [hbA p s,hbA' p s])
  have hJBb (s : ℝ) : ‖jetBlock (B p s) (B' p s)‖ ≤ 2*M :=
    (jetBlock_norm _ _).trans (by linarith [hbB p s,hbB' p s])
  have h := flow_L1_difference (jetBlock_continuous (A p) (A' p) (hA p) (hA' p))
    (jetBlock_continuous (B p) (B' p) (hB p) (hB' p)) (by positivity : 0 ≤ 2*M)
    (by positivity : 0 ≤ 2*M) hJAb hJBb (x,0) ht
  rw [← flow_jet A A' hA hA' hM hbA hbA' x p t,
    ← flow_jet B B' hB hB' hM hbB hbB' x p t] at h
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,jetBlock_sub,norm_zero,
    max_eq_left (norm_nonneg x)] using h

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Local-in-parameter actual jet stability. The parameter universe is not
silently restricted; coefficients outside the admissible set are unused. -/
theorem flow_jet_L1_difference_pointwise
    (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (p : H) (hA : Continuous (A p)) (hB : Continuous (B p))
    (hA' : Continuous (A' p)) (hB' : Continuous (B' p))
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ s,‖A p s‖ ≤ M) (hbB : ∀ s,‖B p s‖ ≤ M)
    (hbA' : ∀ s,‖A' p s‖ ≤ M) (hbB' : ∀ s,‖B' p s‖ ≤ M)
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    max ‖flow (A p) x t-flow (B p) x t‖ ‖flowD A A' x p t-flowD B B' x p t‖ ≤
      ‖x‖*Real.exp ((∫ s in (0:ℝ)..t,‖jetBlock (A p s) (A' p s)‖)+
        (∫ s in (0:ℝ)..t,‖jetBlock (B p s) (B' p s)‖)) *
        (∫ s in (0:ℝ)..t,‖jetBlock (A p s-B p s) (A' p s-B' p s)‖) := by
  simpa only [flowD_frozen] using flow_jet_L1_difference
    (fun _ : H => A p) (fun _ : H => B p) (fun _ : H => A' p) (fun _ : H => B' p)
    (fun _ => hA) (fun _ => hB) (fun _ => hA') (fun _ => hB') hM
    (fun _ => hbA) (fun _ => hbB) (fun _ => hbA') (fun _ => hbB') x p ht

/-- Quantitative C1 endpoint stability for the genuine Frechet derivatives on
an admissible open connected parameter domain. The right side depends on L1
coefficient and jet norms, so it does not lose a factor equal to pulse duration. -/
theorem flow_fderiv_L1_difference_on
    (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    {S : Set H} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hB : ∀ p ∈ S,Continuous (B p))
    (hA' : ∀ p ∈ S,Continuous (A' p)) (hB' : ∀ p ∈ S,Continuous (B' p))
    (hdA : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => A q t) (A' p t) p)
    (hdB : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => B q t) (B' p t) p)
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ p ∈ S,∀ s,‖A p s‖ ≤ M)
    (hbB : ∀ p ∈ S,∀ s,‖B p s‖ ≤ M) (hbA' : ∀ p ∈ S,∀ s,‖A' p s‖ ≤ M)
    (hbB' : ∀ p ∈ S,∀ s,‖B' p s‖ ≤ M)
    (x : E) {p : H} (hp : p ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    max ‖flow (A p) x t-flow (B p) x t‖
        ‖fderiv ℝ (fun q => flow (A q) x t) p-fderiv ℝ (fun q => flow (B q) x t) p‖ ≤
      ‖x‖*Real.exp ((∫ s in (0:ℝ)..t,‖jetBlock (A p s) (A' p s)‖)+
        (∫ s in (0:ℝ)..t,‖jetBlock (B p s) (B' p s)‖)) *
        (∫ s in (0:ℝ)..t,‖jetBlock (A p s-B p s) (A' p s-B' p s)‖) := by
  rw [(flow_hasFDerivAt_parameter_on A A' hS hSc hA hA' hdA hM hbA hbA' x hp t).fderiv,
    (flow_hasFDerivAt_parameter_on B B' hS hSc hB hB' hdB hM hbB hbB' x hp t).fderiv]
  exact flow_jet_L1_difference_pointwise A B A' B' p (hA p hp) (hB p hp)
    (hA' p hp) (hB' p hp) hM (hbA p hp) (hbB p hp) (hbA' p hp) (hbB' p hp) x ht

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open MeasureTheory
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Rescaling an integrated error introduces NO pulse-duration factor. -/
lemma slow_time_integral_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ℝ → F) (a : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ τ in (0:ℝ)..1,‖T • X (a+T*τ)‖)=(∫ t in a..a+T,‖X t‖) := by
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos hT]
  rw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_comp_add_mul (f := fun t => ‖X t‖)
    (a := (0:ℝ)) (b := 1) hT.ne' a
  rw [he]
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul]
  field_simp

omit [CompleteSpace E] in
lemma jetBlock_integral_le {A : ℝ → E →L[ℝ] E}
    {A' : ℝ → H →L[ℝ] E →L[ℝ] E}
    (hA : Continuous A) (hA' : Continuous A') {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t,‖jetBlock (A s) (A' s)‖) ≤
      (∫ s in (0:ℝ)..t,‖A s‖)+(∫ s in (0:ℝ)..t,‖A' s‖) := by
  have hc := jetBlock_continuous A A' hA hA'
  have hnc := Continuous.norm (E := E×(H →L[ℝ] E) →L[ℝ] E×(H →L[ℝ] E)) hc
  calc
    _ ≤ ∫ s in (0:ℝ)..t,‖A s‖+‖A' s‖ :=
      intervalIntegral.integral_mono_on (f := fun s => ‖jetBlock (A s) (A' s)‖) ht
        (hnc.intervalIntegrable 0 t)
        ((hA.norm.add (Continuous.norm (E := H →L[ℝ] E →L[ℝ] E) hA')).intervalIntegrable 0 t) (fun _ _ => jetBlock_norm _ _)
    _ = _ := intervalIntegral.integral_add (hA.norm.intervalIntegrable 0 t)
      ((Continuous.norm (E := H →L[ℝ] E →L[ℝ] E) hA').intervalIntegrable 0 t)

/-- The actual flow AND its genuine parameter Frechet derivative converge in
C1 from integrated coefficient errors. All resulting constants are independent
of the (possibly large) global M used only to construct/differentiate PB flow. -/
theorem pulse_endpoint_C1_of_integrated_errors
    (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    {S : Set H} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hB : ∀ p ∈ S,Continuous (B p))
    (hA' : ∀ p ∈ S,Continuous (A' p)) (hB' : ∀ p ∈ S,Continuous (B' p))
    (hdA : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => A q t) (A' p t) p)
    (hdB : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => B q t) (B' p t) p)
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ p ∈ S,∀ s,‖A p s‖ ≤ M)
    (hbB : ∀ p ∈ S,∀ s,‖B p s‖ ≤ M) (hbA' : ∀ p ∈ S,∀ s,‖A' p s‖ ≤ M)
    (hbB' : ∀ p ∈ S,∀ s,‖B' p s‖ ≤ M)
    (x : E) {p : H} (hp : p ∈ S) {C η : ℝ}
    (hIB : (∫ s in (0:ℝ)..1,‖B p s‖)+(∫ s in (0:ℝ)..1,‖B' p s‖) ≤ C)
    (hIE : (∫ s in (0:ℝ)..1,‖A p s-B p s‖)+
      (∫ s in (0:ℝ)..1,‖A' p s-B' p s‖) ≤ C*η) :
    max ‖flow (A p) x 1-flow (B p) x 1‖
        ‖fderiv ℝ (fun q => flow (A q) x 1) p-fderiv ℝ (fun q => flow (B q) x 1) p‖ ≤
      ‖x‖*Real.exp (2*C+C*η)*(C*η) := by
  have hJ := jetBlock_integral_le (hB p hp) (hB' p hp) (by norm_num : (0:ℝ) ≤ 1)
  have hJE := jetBlock_integral_le ((hA p hp).sub (hB p hp))
    ((hA' p hp).sub (hB' p hp)) (by norm_num : (0:ℝ) ≤ 1)
  have hJA : (∫ s in (0:ℝ)..1,‖jetBlock (A p s) (A' p s)‖) ≤ C+C*η := by
    have he : ∀ s,jetBlock (A p s) (A' p s)=jetBlock (B p s) (B' p s)+
        jetBlock (A p s-B p s) (A' p s-B' p s) := by
      intro s; rw [← jetBlock_sub]; abel
    have hAc0 := jetBlock_continuous _ _ (hA p hp) (hA' p hp)
    have hAc := Continuous.norm (E := E×(H →L[ℝ] E) →L[ℝ] E×(H →L[ℝ] E)) hAc0
    have hBc0 := jetBlock_continuous _ _ (hB p hp) (hB' p hp)
    have hBc := Continuous.norm (E := E×(H →L[ℝ] E) →L[ℝ] E×(H →L[ℝ] E)) hBc0
    have hEc0 := jetBlock_continuous _ _ ((hA p hp).sub (hB p hp))
      ((hA' p hp).sub (hB' p hp))
    have hEc := Continuous.norm (E := E×(H →L[ℝ] E) →L[ℝ] E×(H →L[ℝ] E)) hEc0
    calc
      _ ≤ ∫ s in (0:ℝ)..1,‖jetBlock (B p s) (B' p s)‖+
          ‖jetBlock (A p s-B p s) (A' p s-B' p s)‖ :=
        intervalIntegral.integral_mono_on (by norm_num) (hAc.intervalIntegrable 0 1)
          ((hBc.add hEc).intervalIntegrable 0 1) (fun s _ => by rw [he s]; exact norm_add_le (jetBlock (B p s) (B' p s)) (jetBlock (A p s-B p s) (A' p s-B' p s)))
      _ = (∫ s in (0:ℝ)..1,‖jetBlock (B p s) (B' p s)‖)+
          (∫ s in (0:ℝ)..1,‖jetBlock (A p s-B p s) (A' p s-B' p s)‖) :=
        intervalIntegral.integral_add (hBc.intervalIntegrable 0 1) (hEc.intervalIntegrable 0 1)
      _ ≤ C+C*η := add_le_add (hJ.trans hIB) (hJE.trans hIE)
  have hbound := flow_fderiv_L1_difference_on A B A' B' hS hSc hA hB hA' hB' hdA hdB
    hM hbA hbB hbA' hbB' x hp (by norm_num : (0:ℝ) ≤ 1)
  apply hbound.trans
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
    apply Real.exp_le_exp.2
    linarith [hJ.trans hIB]
  · exact hJE.trans hIE
  · exact intervalIntegral.integral_nonneg_of_forall (by norm_num)
      (fun s => norm_nonneg (jetBlock (A p s-B p s) (A' p s-B' p s)))
  · positivity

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {H F ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Finite-direction estimates control the genuine derivative operator norm.
No interchange of supremum and integral is used. -/
lemma opNorm_le_sum_basis (b : OrthonormalBasis ι ℝ H) (L : H →L[ℝ] F) :
    ‖L‖ ≤ ∑ i,‖L (b i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) 
  intro x
  calc
    ‖L x‖ = ‖∑ i,⟪b i,x⟫_ℝ • L (b i)‖ := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i,‖⟪b i,x⟫_ℝ • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖x‖*‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have h : ‖⟪b i,x⟫_ℝ‖ ≤ ‖x‖ := by
        simpa only [b.norm_eq_one i,one_mul] using (norm_inner_le_norm (𝕜 := ℝ) (b i) x)
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = (∑ i,‖L (b i)‖)*‖x‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Turning the integrated raywise Riccati-jet estimates into the C1 operator
estimate costs only the FIXED parameter dimension, never the pulse duration. -/
theorem integrated_opNorm_le_basis_sum (b : OrthonormalBasis ι ℝ H)
    {L : ℝ → H →L[ℝ] F} {a z C : ℝ} (haz : a ≤ z)
    (hL : ContinuousOn L (Set.Icc a z))
    (hI : ∀ i,(∫ t in a..z,‖L t (b i)‖) ≤ C) :
    (∫ t in a..z,‖L t‖) ≤ (Fintype.card ι:ℝ)*C := by
  have hc (i : ι) : ContinuousOn (fun t => ‖L t (b i)‖) (Set.Icc a z) :=
    (hL.clm_apply continuousOn_const).norm
  calc
    _ ≤ ∫ t in a..z,∑ i,‖L t (b i)‖ :=
      intervalIntegral.integral_mono_on haz (hL.norm.intervalIntegrable_of_Icc haz)
        ((continuousOn_finsetSum _ (fun i _ => hc i)).intervalIntegrable_of_Icc haz)
        (fun _ _ => opNorm_le_sum_basis b _)
    _ = ∑ i,∫ t in a..z,‖L t (b i)‖ := by
      rw [intervalIntegral.integral_finsetSum]
      intro i _;exact (hc i).intervalIntegrable_of_Icc haz
    _ ≤ ∑ _i : ι,C := Finset.sum_le_sum fun i _ => hI i
    _ = _ := by simp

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open MeasureTheory
variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed contraction lifts value and genuine parameter derivative L1
errors to the endpoint flow, without a dimension- or duration-dependent loss.
Taking L to be left multiplication gives the actual operator endpoint. -/
theorem pulse_endpoint_C1_of_contracted_errors
    (L : V →L[ℝ] E →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (A B : H → ℝ → V) (A' B' : H → ℝ → H →L[ℝ] V)
    {S : Set H} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ p ∈ S,Continuous (A p)) (hB : ∀ p ∈ S,Continuous (B p))
    (hA' : ∀ p ∈ S,Continuous (A' p)) (hB' : ∀ p ∈ S,Continuous (B' p))
    (hdA : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => A q t) (A' p t) p)
    (hdB : ∀ p ∈ S,∀ t,HasFDerivAt (fun q => B q t) (B' p t) p)
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ p ∈ S,∀ s,‖A p s‖ ≤ M)
    (hbB : ∀ p ∈ S,∀ s,‖B p s‖ ≤ M) (hbA' : ∀ p ∈ S,∀ s,‖A' p s‖ ≤ M)
    (hbB' : ∀ p ∈ S,∀ s,‖B' p s‖ ≤ M)
    (x : E) {p : H} (hp : p ∈ S) {C η : ℝ}
    (hIB : (∫ s in (0:ℝ)..1,‖B p s‖)+(∫ s in (0:ℝ)..1,‖B' p s‖) ≤ C)
    (hIE : (∫ s in (0:ℝ)..1,‖A p s-B p s‖)+
      (∫ s in (0:ℝ)..1,‖A' p s-B' p s‖) ≤ C*η) :
    max ‖flow (fun t => L (A p t)) x 1-flow (fun t => L (B p t)) x 1‖
        ‖fderiv ℝ (fun q => flow (fun t => L (A q t)) x 1) p-
          fderiv ℝ (fun q => flow (fun t => L (B q t)) x 1) p‖ ≤
      ‖x‖*Real.exp (2*C+C*η)*(C*η) := by
  have hl (v : V) : ‖L v‖ ≤ ‖v‖ :=
    (L.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg v)).trans_eq (one_mul _))
  have hl' (T : H →L[ℝ] V) : ‖L.comp T‖ ≤ ‖T‖ :=
    (L.opNorm_comp_le T).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg T)).trans_eq (one_mul _))
  have hli (f : ℝ → V) (hf : Continuous f) :
      (∫ t in (0:ℝ)..1,‖L (f t)‖) ≤ ∫ t in (0:ℝ)..1,‖f t‖ :=
    intervalIntegral.integral_mono_on (by norm_num) ((L.continuous.comp hf).norm.intervalIntegrable 0 1)
      (hf.norm.intervalIntegrable 0 1) (fun t _ => hl _)
  have hli' (f : ℝ → H →L[ℝ] V) (hf : Continuous f) :
      (∫ t in (0:ℝ)..1,‖L.comp (f t)‖) ≤ ∫ t in (0:ℝ)..1,‖f t‖ :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.clm_comp hf).norm.intervalIntegrable 0 1)
      (hf.norm.intervalIntegrable 0 1) (fun t _ => hl' _)
  apply pulse_endpoint_C1_of_integrated_errors
    (fun q t => L (A q t)) (fun q t => L (B q t))
    (fun q t => L.comp (A' q t)) (fun q t => L.comp (B' q t)) hS hSc
    (fun q hq => L.continuous.comp (hA q hq)) (fun q hq => L.continuous.comp (hB q hq))
    (fun q hq => continuous_const.clm_comp (hA' q hq))
    (fun q hq => continuous_const.clm_comp (hB' q hq))
    (fun q hq t => L.hasFDerivAt.comp q (hdA q hq t))
    (fun q hq t => L.hasFDerivAt.comp q (hdB q hq t))
    hM (fun q hq t => (hl _).trans (hbA q hq t))
    (fun q hq t => (hl _).trans (hbB q hq t))
    (fun q hq t => (hl' _).trans (hbA' q hq t))
    (fun q hq t => (hl' _).trans (hbB' q hq t)) x hp
  · exact (add_le_add (hli _ (hB p hp)) (hli' _ (hB' p hp))).trans hIB
  · have ho := add_le_add (hli _ ((hA p hp).sub (hB p hp)))
      (hli' _ ((hA' p hp).sub (hB' p hp)))
    simpa only [Pi.sub_apply,map_sub,ContinuousLinearMap.comp_sub] using ho.trans hIE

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius
variable {E H F ι κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype κ]

/-- Passage from finite Frobenius estimates on the actual Riccati value and
parameter basis rays to the genuine C1 endpoint estimate. The parameter and
angular coordinate constants are fixed before every history map. -/
theorem contracted_endpoint_C1_of_matrix_ray_errors
    (L : (E →L[ℝ] E) →L[ℝ] F →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (e : OrthonormalBasis ι ℝ E) (h : OrthonormalBasis κ ℝ H)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ J : ℝ,C ≤ J ∧ 0 ≤ J ∧
    ∀ (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (S : Set H) (p : H) (M η : ℝ) (x : F),
      IsOpen S → IsPreconnected S → p ∈ S →
      (∀ q ∈ S,Continuous (A q)) → (∀ q ∈ S,Continuous (B q)) →
      (∀ q ∈ S,Continuous (A' q)) → (∀ q ∈ S,Continuous (B' q)) →
      (∀ q ∈ S,∀ t,HasFDerivAt (fun r => A r t) (A' q t) q) →
      (∀ q ∈ S,∀ t,HasFDerivAt (fun r => B r t) (B' q t) q) →
      0 ≤ M → 0 ≤ η →
      (∀ q ∈ S,∀ t,‖A q t‖ ≤ M) → (∀ q ∈ S,∀ t,‖B q t‖ ≤ M) →
      (∀ q ∈ S,∀ t,‖A' q t‖ ≤ M) → (∀ q ∈ S,∀ t,‖B' q t‖ ≤ M) →
      (∫ t in (0:ℝ)..1,‖B p t‖)+(∫ t in (0:ℝ)..1,‖B' p t‖) ≤ C →
      (∫ t in (0:ℝ)..1,‖orthogonalMatrix e (A p t)-orthogonalMatrix e (B p t)‖) ≤ η →
      (∀ i,(∫ t in (0:ℝ)..1,‖orthogonalMatrix e (A' p t (h i))-
        orthogonalMatrix e (B' p t (h i))‖) ≤ η) →
      max ‖flow (fun t => L (A p t)) x 1-flow (fun t => L (B p t)) x 1‖
        ‖fderiv ℝ (fun q => flow (fun t => L (A q t)) x 1) p-fderiv ℝ (fun q => flow (fun t => L (B q t)) x 1) p‖ ≤
        ‖x‖*Real.exp (2*J+J*η)*(J*η) := by
  obtain ⟨K,hK,hk⟩ := orthogonalMatrix_norm_bound e
  let J := C+K*(1+(Fintype.card κ:ℝ))
  have hCJ : C ≤ J := le_add_of_nonneg_right (mul_nonneg hK.le (by positivity))
  have hJ : 0 ≤ J := hC.trans hCJ
  refine ⟨J,hCJ,hJ,?_⟩
  intro A B A' B' S p M η x hS hSc hp hA hB hA' hB' hdA hdB hM hη
    hbA hbB hbA' hbB' hIB hI₀ hI₁
  have hi₀ := integrated_matrix_error_to_operator (by norm_num : (0:ℝ) ≤ 1) e hk
    (hA p hp).continuousOn (hB p hp).continuousOn
  have hi₀' : (∫ t in (0:ℝ)..1,‖A p t-B p t‖) ≤ K*η :=
    hi₀.trans (mul_le_mul_of_nonneg_left hI₀ hK.le)
  have hr (i : κ) : (∫ t in (0:ℝ)..1,‖(A' p t-B' p t) (h i)‖) ≤ K*η := by
    have hii := integrated_matrix_error_to_operator (P := fun t => A' p t (h i))
      (Q := fun t => B' p t (h i)) (by norm_num : (0:ℝ) ≤ 1) e hk
      ((hA' p hp).clm_apply continuous_const).continuousOn
      ((hB' p hp).clm_apply continuous_const).continuousOn
    exact hii.trans (mul_le_mul_of_nonneg_left (hI₁ i) hK.le)
  have hi₁ := integrated_opNorm_le_basis_sum h (by norm_num : (0:ℝ) ≤ 1)
    ((hA' p hp).sub (hB' p hp)).continuousOn hr
  have hi : (∫ t in (0:ℝ)..1,‖A p t-B p t‖)+
      (∫ t in (0:ℝ)..1,‖A' p t-B' p t‖) ≤ J*η := by
    calc
      _ ≤ K*η+(Fintype.card κ:ℝ)*(K*η) := add_le_add hi₀' hi₁
      _ ≤ J*η := by dsimp [J] <;> nlinarith [mul_nonneg hC hη]
  exact pulse_endpoint_C1_of_contracted_errors L hL A B A' B' hS hSc hA hB hA' hB'
    hdA hdB hM hbA hbB hbA' hbB' x hp (hIB.trans hCJ) hi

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype κ]

/-- Passage from finite Frobenius estimates on the actual Riccati value and
parameter basis rays to the genuine C1 endpoint estimate. The parameter and
angular coordinate constants are fixed before every history map. -/
theorem operator_endpoint_C1_of_matrix_ray_errors
    (e : OrthonormalBasis ι ℝ E) (h : OrthonormalBasis κ ℝ H)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ J : ℝ,C ≤ J ∧ 0 ≤ J ∧
    ∀ (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (S : Set H) (p : H) (M η : ℝ),
      IsOpen S → IsPreconnected S → p ∈ S →
      (∀ q ∈ S,Continuous (A q)) → (∀ q ∈ S,Continuous (B q)) →
      (∀ q ∈ S,Continuous (A' q)) → (∀ q ∈ S,Continuous (B' q)) →
      (∀ q ∈ S,∀ t,HasFDerivAt (fun r => A r t) (A' q t) q) →
      (∀ q ∈ S,∀ t,HasFDerivAt (fun r => B r t) (B' q t) q) →
      0 ≤ M → 0 ≤ η →
      (∀ q ∈ S,∀ t,‖A q t‖ ≤ M) → (∀ q ∈ S,∀ t,‖B q t‖ ≤ M) →
      (∀ q ∈ S,∀ t,‖A' q t‖ ≤ M) → (∀ q ∈ S,∀ t,‖B' q t‖ ≤ M) →
      (∫ t in (0:ℝ)..1,‖B p t‖)+(∫ t in (0:ℝ)..1,‖B' p t‖) ≤ C →
      (∫ t in (0:ℝ)..1,‖orthogonalMatrix e (A p t)-orthogonalMatrix e (B p t)‖) ≤ η →
      (∀ i,(∫ t in (0:ℝ)..1,‖orthogonalMatrix e (A' p t (h i))-
        orthogonalMatrix e (B' p t (h i))‖) ≤ η) →
      max ‖flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A p t)) 1 1-flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B p t)) 1 1‖
        ‖fderiv ℝ (fun q => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A q t)) 1 1) p-fderiv ℝ (fun q => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q t)) 1 1) p‖ ≤
        Real.exp (2*J+J*η)*(J*η) := by
  obtain ⟨J,hCJ,hJ,h⟩ := contracted_endpoint_C1_of_matrix_ray_errors
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)) (ContinuousLinearMap.opNorm_mul_le _ _) e h hC
  refine ⟨J,hCJ,hJ,?_⟩
  intro A B A' B' S p M η hS hSc hp hA hB hA' hB' hdA hdB hM hη hbA hbB hbA' hbB' hIB hI₀ hI₁
  have he := h A B A' B' S p M η 1 hS hSc hp hA hB hA' hB' hdA hdB hM hη hbA hbB hbA' hbB' hIB hI₀ hI₁
  apply he.trans
  calc
    _ ≤ 1*Real.exp (2*J+J*η)*(J*η) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hJ hη)
      exact mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (Real.exp_pos _).le
    _ = _ := by rw [one_mul]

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
lemma clip01_continuous : Continuous clip01 :=
  continuous_const.min (continuous_const.max continuous_id)
lemma clip01_mem (t : ℝ) : clip01 t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
lemma clip01_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : clip01 t=t := by
  rw [clip01,max_eq_right ht.1,min_eq_right ht.2]
lemma integral_clip01 (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1,f (clip01 t))=∫ t in (0:ℝ)..1,f t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  change f (clip01 t)=f t
  rw [clip01_eq ht]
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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype κ]

/-- Passage from finite Frobenius estimates on the actual Riccati value and
parameter basis rays to the genuine C1 endpoint estimate. The parameter and
angular coordinate constants are fixed before every history map. -/
theorem clipped_operator_endpoint_C1_of_matrix_ray_errors
    (e : OrthonormalBasis ι ℝ E) (h : OrthonormalBasis κ ℝ H)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ J : ℝ,C ≤ J ∧ 0 ≤ J ∧
    ∀ (A B : H → ℝ → E →L[ℝ] E) (A' B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (S : Set H) (p : H) (M η : ℝ),
      IsOpen S → IsPreconnected S → p ∈ S →
      (∀ q ∈ S,ContinuousOn (A q) (Set.Icc (0:ℝ) 1)) → (∀ q ∈ S,ContinuousOn (B q) (Set.Icc (0:ℝ) 1)) →
      (∀ q ∈ S,ContinuousOn (A' q) (Set.Icc (0:ℝ) 1)) → (∀ q ∈ S,ContinuousOn (B' q) (Set.Icc (0:ℝ) 1)) →
      (∀ q ∈ S,∀ t ∈ Set.Icc (0:ℝ) 1,HasFDerivAt (fun r => A r t) (A' q t) q) →
      (∀ q ∈ S,∀ t ∈ Set.Icc (0:ℝ) 1,HasFDerivAt (fun r => B r t) (B' q t) q) →
      0 ≤ M → 0 ≤ η →
      (∀ q ∈ S,∀ t ∈ Set.Icc (0:ℝ) 1,‖A q t‖ ≤ M) → (∀ q ∈ S,∀ t ∈ Set.Icc (0:ℝ) 1,‖B q t‖ ≤ M) →
      (∀ q ∈ S,∀ t ∈ Set.Icc (0:ℝ) 1,‖A' q t‖ ≤ M) → (∀ q ∈ S,∀ t ∈ Set.Icc (0:ℝ) 1,‖B' q t‖ ≤ M) →
      (∫ t in (0:ℝ)..1,‖B p t‖)+(∫ t in (0:ℝ)..1,‖B' p t‖) ≤ C →
      (∫ t in (0:ℝ)..1,‖orthogonalMatrix e (A p t)-orthogonalMatrix e (B p t)‖) ≤ η →
      (∀ i,(∫ t in (0:ℝ)..1,‖orthogonalMatrix e (A' p t (h i))-
        orthogonalMatrix e (B' p t (h i))‖) ≤ η) →
      max ‖flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A p (clip01 t))) 1 1-flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B p (clip01 t))) 1 1‖
        ‖fderiv ℝ (fun q => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A q (clip01 t))) 1 1) p-fderiv ℝ (fun q => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q (clip01 t))) 1 1) p‖ ≤
        Real.exp (2*J+J*η)*(J*η) := by
  obtain ⟨J,hCJ,hJ,he⟩ := operator_endpoint_C1_of_matrix_ray_errors e h hC
  refine ⟨J,hCJ,hJ,?_⟩
  intro A B A' B' S p M η hS hSc hp hA hB hA' hB' hdA hdB hM hη hbA hbB hbA' hbB' hIB hI₀ hI₁
  apply he (fun q t => A q (clip01 t)) (fun q t => B q (clip01 t))
    (fun q t => A' q (clip01 t)) (fun q t => B' q (clip01 t)) S p M η hS hSc hp
    (fun q hq => (hA q hq).comp_continuous clip01_continuous clip01_mem)
    (fun q hq => (hB q hq).comp_continuous clip01_continuous clip01_mem)
    (fun q hq => (hA' q hq).comp_continuous clip01_continuous clip01_mem)
    (fun q hq => (hB' q hq).comp_continuous clip01_continuous clip01_mem)
    (fun q hq t => hdA q hq _ (clip01_mem t))
    (fun q hq t => hdB q hq _ (clip01_mem t)) hM hη
    (fun q hq t => hbA q hq _ (clip01_mem t))
    (fun q hq t => hbB q hq _ (clip01_mem t))
    (fun q hq t => hbA' q hq _ (clip01_mem t))
    (fun q hq t => hbB' q hq _ (clip01_mem t))
  · rw [integral_clip01 (fun t => ‖B p t‖),integral_clip01 (fun t => ‖B' p t‖)]
    exact hIB
  · rw [integral_clip01 (fun t => ‖orthogonalMatrix e (A p t)-orthogonalMatrix e (B p t)‖)]
    exact hI₀
  · intro i
    rw [integral_clip01 (fun t => ‖orthogonalMatrix e (A' p t (h i))-orthogonalMatrix e (B' p t (h i))‖)]
    exact hI₁ i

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- PB iteration uses only coefficient values on the actual elapsed interval. -/
lemma term_congr_interval {A B : ℝ → E →L[ℝ] E} {b : ℝ}
    (hAB : EqOn A B (Icc 0 b)) (x : E) (n : ℕ) :
    ∀ t ∈ Icc 0 b,term A x n t=term B x n t := by
  induction n with
  | zero => intro t ht; rfl
  | succ n ih =>
    intro t ht
    simp only [term]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hsb : s ∈ Icc 0 b := ⟨hs.1,hs.2.trans ht.2⟩
    change A s (term A x n s)=B s (term B x n s)
    rw [hAB hsb,ih s hsb]

/-- Exact identity, not an endpoint estimate, under exterior coefficient
extension; this also identifies genuine parameter derivatives by congruence. -/
lemma flow_congr_interval {A B : ℝ → E →L[ℝ] E} {b : ℝ}
    (hAB : EqOn A B (Icc 0 b)) (x : E) {t : ℝ} (ht : t ∈ Icc 0 b) :
    flow A x t=flow B x t := by
  unfold flow
  apply tsum_congr
  intro n
  exact term_congr_interval hAB x n t ht

lemma flow_clip01_endpoint (A : ℝ → E →L[ℝ] E) (x : E) :
    flow (fun t => A (clip01 t)) x 1=flow A x 1 :=
  flow_congr_interval (fun t ht => congrArg A (clip01_eq ht)) x ⟨by norm_num,le_rfl⟩

/-- The Frobenius integrated error of the normalized coefficient is EXACTLY
that of the actual physical-time Riccati comparison. No factor T is lost. -/
lemma normalized_matrix_integral {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (P S : ℝ → F) (v : ℝ → ℝ) (I : F) (a : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ u in (0:ℝ)..1,‖L (T • (P (a+T*u)-v (a+T*u) • I))-L (S u)‖)=
    ∫ t in a..a+T,‖L (P t)-L (v t • I+T⁻¹ • S (T⁻¹*(t-a)))‖ := by
  let X : ℝ → G := fun t => L (P t)-L (v t • I+T⁻¹ • S (T⁻¹*(t-a)))
  have he (u : ℝ) :
      L (T • (P (a+T*u)-v (a+T*u) • I))-L (S u)=T • X (a+T*u) := by
    have hu : T⁻¹*(a+T*u-a)=u := by field_simp <;> ring
    dsimp [X]
    rw [hu]
    simp only [map_smul,map_sub,map_add,smul_sub,smul_add,smul_smul,mul_inv_cancel₀ hT.ne',one_smul]
    module
  calc
    _ = ∫ u in (0:ℝ)..1,‖T • X (a+T*u)‖ := by
      apply intervalIntegral.integral_congr
      intro u _
      exact congrArg norm (he u)
    _ = _ := slow_time_integral_norm X a hT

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace E] in
/-- Exact restart, independent of earlier coefficients, follows from interval
ODE uniqueness with the actual incoming value, not an artificially reset value. -/
lemma solution_unique_on_Icc {A : ℝ → E →L[ℝ] E} {M a b : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Ico a b,‖A t‖ ≤ M) {f g : ℝ → E}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : ∀ t ∈ Set.Ico a b,HasDerivAt f (A t (f t)) t)
    (hg : ∀ t ∈ Set.Ico a b,HasDerivAt g (A t (g t)) t)
    (he : f a=g a) : Set.EqOn f g (Set.Icc a b) := by
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => Set.univ) (K := ⟨M,hM⟩)
    (fun t ht => ((A t).lipschitz.weaken (hb t ht)).lipschitzOnWith)
    hfc (fun t ht => (hf t ht).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    hgc (fun t ht => (hg t ht).hasDerivWithinAt) (fun _ _ => Set.mem_univ _) he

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma scalarNormalized_initial (v : ℝ → ℝ) (a : ℝ) (f : ℝ → E) :
    scalarNormalized v a f a=f a := by simp [scalarNormalized]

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Local normalization: only integrability from a to t and continuity at t
are required of the scalar baseline. Irrelevant pre-pulse poles are allowed. -/
lemma scalarNormalized_deriv_local {v : ℝ → ℝ} {a t : ℝ}
    (hvint : IntervalIntegrable v volume a t) (hvmeas : StronglyMeasurableAtFilter v (𝓝 t))
    (hv : ContinuousAt v t) {P : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hf : HasDerivAt f (P t (f t)) t) :
    HasDerivAt (scalarNormalized v a f)
      ((P t-v t • ContinuousLinearMap.id ℝ E) (scalarNormalized v a f t)) t := by
  have hi := intervalIntegral.integral_hasDerivAt_right hvint hvmeas hv
  have hd := hi.neg.exp.smul hf
  apply hd.congr_deriv
  simp only [sub_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,scalarNormalized]
  module

omit [CompleteSpace E] in
lemma scalarNormalized_rescaled_deriv_local {v : ℝ → ℝ} {a T τ : ℝ}
    (hvint : IntervalIntegrable v volume a (a+T*τ))
    (hvmeas : StronglyMeasurableAtFilter v (𝓝 (a+T*τ)))
    (hv : ContinuousAt v (a+T*τ)) {P : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hf : HasDerivAt f (P (a+T*τ) (f (a+T*τ))) (a+T*τ)) :
    HasDerivAt (fun u => scalarNormalized v a f (a+T*u))
      ((T • (P (a+T*τ)-v (a+T*τ) • ContinuousLinearMap.id ℝ E))
        (scalarNormalized v a f (a+T*τ))) τ := by
  have hc : HasDerivAt (fun u : ℝ => a+T*u) T τ := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id τ).const_mul T).const_add a
  simpa only [Function.comp_def,smul_apply] using
    (scalarNormalized_deriv_local hvint hvmeas hv hf).scomp τ hc

/-- Exact identification of the normalized actual solution with PB flow,
using derivatives only on the pulse. The exterior extension is applied only
to its coefficient, never to the unknown solution or its derivative. -/
theorem scalarNormalized_eq_flow_on {v : ℝ → ℝ} {a T : ℝ}
    (hT : 0 ≤ T) (hvc : ∀ t ∈ Icc a (a+T),ContinuousAt v t)
    (hvm : StronglyMeasurable v)
    {P : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hf : ∀ t ∈ Icc a (a+T),HasDerivAt f (P t (f t)) t)
    {C : ℝ → E →L[ℝ] E}
    (hC : Continuous C) {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ t,‖C t‖ ≤ M)
    (hCe : ∀ τ ∈ Icc (0:ℝ) 1,
      C τ=T • (P (a+T*τ)-v (a+T*τ) • ContinuousLinearMap.id ℝ E)) :
    ∀ τ ∈ Icc (0:ℝ) 1,
      scalarNormalized v a f (a+T*τ)=flow C (f a) τ := by
  have hvcOn : ContinuousOn v (Icc a (a+T)) := fun t ht => (hvc t ht).continuousWithinAt
  have hτt (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : a+T*τ ∈ Icc a (a+T) := by
    constructor <;> nlinarith [mul_nonneg hT hτ.1,mul_le_mul_of_nonneg_left hτ.2 hT]
  have hd (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => scalarNormalized v a f (a+T*u))
        (C τ (scalarNormalized v a f (a+T*τ))) τ := by
    rw [hCe τ hτ]
    have ht := hτt τ hτ
    apply scalarNormalized_rescaled_deriv_local _ hvm.stronglyMeasurableAtFilter (hvc _ ht) (hf _ ht)
    exact (hvcOn.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  apply solution_unique_on_Icc hM (fun t _ => hCb t)
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    ((continuous_iff_continuousAt.2 fun τ => (flow_hasDerivAt hC hM hCb (f a) τ).continuousAt).continuousOn)
    (fun τ hτ => hd τ ⟨hτ.1,hτ.2.le⟩)
    (fun τ _ => flow_hasDerivAt hC hM hCb (f a) τ)
  simp only [mul_zero,add_zero,scalarNormalized_initial,flow_initial]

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_10
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_10
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_10_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_10_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_10_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_10_r46a521_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
/-- The actual normalized value transmission, not a surrogate first-order
solution, is EXACTLY the clipped slow-time operator PB endpoint. -/
theorem actual_normalized_value_endpoint
    {A : ℝ → E →L[ℝ] E} {b v : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnA : ∀ t,‖A t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hpos : ∀ t w,0 ≤ inner ℝ w (A t w)) {l a T : ℝ}
    (hl : 0 < l) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hvc : ∀ t ∈ Icc a (a+T),ContinuousAt v t) (hvm : StronglyMeasurable v) :
    Real.exp (-(∫ t in a..a+T,v t)) •
      (operatorValue A b l (a+T)*Ring.inverse (operatorValue A b l a)) =
      flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
        (T • (slope A b l (a+T*clip01 u)-
          v (a+T*clip01 u) • (1:E →L[ℝ] E)))) 1 1 := by
  let V := operatorValue A b l
  let P := slope A b l
  let f : ℝ → E →L[ℝ] E := fun t => V t*Ring.inverse (V a)
  let F : ℝ → E →L[ℝ] E := fun u => T • (P (a+T*u)-v (a+T*u) • 1)
  let C := fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (F (clip01 u))
  have hunit (t : ℝ) (ht : 0 ≤ t) := operatorValue_isUnit hA hb hMA hMb hnA hnb hpos hl ht
  have hτt (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : a+T*u ∈ Icc a (a+T) := by
    constructor <;> nlinarith [mul_nonneg hT hu.1,mul_le_mul_of_nonneg_left hu.2 hT]
  have hPc : ContinuousOn P (Ici 0) := by
    intro t ht
    exact (slope_deriv hA hb hMA hMb hnA hnb l t (hunit t ht)).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (Icc (0:ℝ) 1) := by
    have hPcomp : ContinuousOn (fun u : ℝ => P (a+T*u)) (Icc (0:ℝ) 1) :=
      hPc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun u hu => ha.trans (hτt u hu).1)
    have hvcomp : ContinuousOn (fun u : ℝ => v (a+T*u)) (Icc (0:ℝ) 1) :=
      (show ContinuousOn v (Icc a (a+T)) from fun t ht => (hvc t ht).continuousWithinAt).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hτt
    exact (hPcomp.sub (hvcomp.smul (continuousOn_const (c := (1:E →L[ℝ] E))))).const_smul T
  have hFclip : Continuous (fun u => F (clip01 u)) := hFc.comp_continuous clip01_continuous clip01_mem
  have hCc : Continuous C := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous.comp hFclip
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  have hCb (u : ℝ) : ‖C u‖ ≤ max M 0 := by
    calc
      ‖C u‖ ≤ ‖ContinuousLinearMap.mul ℝ (E →L[ℝ] E)‖*‖F (clip01 u)‖ :=
        (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).le_opNorm _
      _ ≤ 1*‖F (clip01 u)‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ max M 0 := by simpa only [one_mul] using (hM _ (clip01_mem u)).trans (le_max_left _ _)
  have hf (t : ℝ) (ht : t ∈ Icc a (a+T)) : HasDerivAt f ((leftAction P t) (f t)) t := by
    have hv := (operatorValue_deriv hA hb hMA hMb hnA hnb l t).mul_const (Ring.inverse (V a))
    apply hv.congr_deriv
    change operatorVelocity A b l t*Ring.inverse (V a) = P t*(V t*Ring.inverse (V a))
    rw [← mul_assoc]
    have he : P t*V t=operatorVelocity A b l t := by
      dsimp [P,V,slope]
      rw [mul_assoc,Ring.inverse_mul_cancel _ (hunit t (ha.trans ht.1)),mul_one]
    rw [he]
  have hCe (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      C u=T • (leftAction P (a+T*u)-v (a+T*u) • ContinuousLinearMap.id ℝ (E →L[ℝ] E)) := by
    dsimp [C]
    rw [clip01_eq hu]
    ext W x
    simp [F,leftAction]
  have he := scalarNormalized_eq_flow_on hT hvc hvm hf hCc (le_max_right M 0) hCb hCe 1 ⟨by norm_num,le_rfl⟩
  have hfa : f a=1 := Ring.mul_inverse_cancel _ (hunit a ha)
  simpa only [scalarNormalized,mul_one,f,hfa,V,C,F,P] using he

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Positivity produces a contraction bound for the inverse actual value
operator. This is uniform over all positive histories and all t >= 0. -/
theorem actual_value_inverse_norm_le_one
    {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnA : ∀ t,‖A t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hpos : ∀ t w,0 ≤ inner ℝ w (A t w)) {l t : ℝ}
    (hl : 0 < l) (ht : 0 ≤ t) :
    ‖Ring.inverse (operatorValue A b l t)‖ ≤ 1 := by
  have hunit (s : ℝ) (hs : 0 ≤ s) := operatorValue_isUnit hA hb hMA hMb hnA hnb hpos hl hs
  have hlower (x : E) : ‖x‖ ≤ ‖operatorValue A b l t x‖ := by
    let y := value A b l x
    let z := velocity A b l x
    have hy (s : ℝ) := value_deriv hA hb hMA hMb hnA hnb l x s
    have hz (s : ℝ) := velocity_deriv hA hb hMA hMb hnA hnb l x s
    have hd (s : ℝ) : HasDerivAt (fun u => inner ℝ (y u) (y u))
        (2*inner ℝ (y s) (z s)) s := by
      convert (hy s).inner ℝ (hy s) using 1 <;> first | rfl |
        (rw [real_inner_comm (z s) (y s)]; ring)
    have hm : MonotoneOn (fun u => inner ℝ (y u) (y u)) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt)
      intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      by_cases hx : x=0
      · subst x
        have hy0 : y s=0 := by
          change value A b l 0 s=0
          exact (value_linear hA hb hMA hMb hnA hnb l s).mk'.map_zero
        rw [hy0,inner_zero_left,mul_zero]
      · exact mul_nonneg (by norm_num)
          (regular_pairing_positive hb hpos hy hz hl
            (by simp only [value_initial,velocity_initial])
            (by simpa only [y,value_initial] using hx) hs0).le
    have h := hm (by simp only [mem_Ici,le_refl]) ht ht
    simp only [y,value_initial,real_inner_self_eq_norm_sq] at h
    have he := operatorValue_apply hA hb hMA hMb hnA hnb l x t
    rw [he]
    nlinarith [norm_nonneg x,norm_nonneg (value A b l x t)]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := hlower (Ring.inverse (operatorValue A b l t) x)
  have he : operatorValue A b l t (Ring.inverse (operatorValue A b l t) x)=x := by
    change (operatorValue A b l t*Ring.inverse (operatorValue A b l t)) x=x
    rw [Ring.mul_inverse_cancel _ (hunit t ht)]
    rfl
  simpa only [he,one_mul] using h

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A coarse finite-time bound used ONLY to justify local parameter
 differentiation; it is not the uniform-history C1 error constant. -/
lemma flowD_norm_bound_pointwise
    (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    {p : H} (hA : Continuous (A p)) (hA' : Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s,‖A p s‖ ≤ M) (hb' : ∀ s,‖A' p s‖ ≤ M)
    (x : E) (t : ℝ) : ‖flowD A A' x p t‖ ≤ ‖x‖*Real.exp (2*M*|t|) := by
  unfold flowD
  apply tsum_of_norm_bounded
    (show HasSum (fun n : ℕ => ‖x‖*((2*M*|t|)^n/(n.factorial:ℝ)))
      (‖x‖*Real.exp (2*M*|t|)) from by
        simpa only [← Real.exp_eq_exp_ℝ] using
          (NormedSpace.expSeries_div_hasSum_exp (2*M*|t|)).mul_left ‖x‖)
  intro n
  simpa only [mul_pow,mul_div_assoc,mul_assoc] using
    termD_bound_at_parameter A A' hA hA' hM hb hb' x n t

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_12
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_12
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_11
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_11
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_11_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_11
/-- The finite-time norm bound needed for differentiation under the PB series
is PRODUCED for the actual slope and actual full parameter jet, uniformly on
the admissible parameter set. No unknown-solution bounds are assumptions. -/
theorem actual_slope_jet_uniform_bound_on
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (S : Set H) (hA : ∀ p ∈ S,Continuous (A p)) (hb : Continuous b)
    (hB' : ∀ p ∈ S,Continuous (B' p))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ p ∈ S,∀ t,‖block (leftAction (A p)) b t‖ ≤ M)
    (hnB' : ∀ p ∈ S,∀ t,‖B' p t‖ ≤ M)
    (hnA : ∀ p ∈ S,∀ t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hpos : ∀ p ∈ S,∀ t w,0 ≤ inner ℝ w (A p t w)) {l R : ℝ}
    (hl : 0 < l) : ∃ N : ℝ,0 ≤ N ∧ ∀ p ∈ S,∀ t ∈ Icc 0 R,
      ‖slope (A p) b l t‖ ≤ N ∧ ‖slopeJet A b B' l p t‖ ≤ N := by
  let x₀ : OperatorPhase E := (1,l • 1)
  let C : ℝ := ‖x₀‖*Real.exp (M*R)
  let D : ℝ := ‖x₀‖*Real.exp (2*M*R)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  refine ⟨C+(1+C)*D,add_nonneg hC (mul_nonneg (by linarith) hD),?_⟩
  intro p hp t ht
  have hbc := block_continuous (leftAction_continuous (hA p hp)) hb
  let Y := flow (block (leftAction (A p)) b) x₀ t
  have hY : ‖Y‖ ≤ C := by
    apply (flow_norm_integral_bound hbc hM (hnB p hp) x₀ ht.1).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (norm_nonneg x₀)
    have hint : (∫ s in (0:ℝ)..t,‖block (leftAction (A p)) b s‖) ≤ ∫ s in (0:ℝ)..t,M :=
      intervalIntegral.integral_mono_on ht.1 (hbc.norm.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun s _ => hnB p hp s)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hint
    exact hint.trans (by nlinarith [ht.2])
  have hinv := actual_value_inverse_norm_le_one (hA p hp) hb hMA hMb (hnA p hp) hnb (hpos p hp) hl ht.1
  have hW : ‖operatorVelocity (A p) b l t‖ ≤ C := by
    change ‖Y.2‖ ≤ C
    exact (norm_snd_le Y).trans hY
  have hP : ‖slope (A p) b l t‖ ≤ C := by
    apply (norm_mul_le _ _).trans
    exact (mul_le_mul hW hinv (norm_nonneg _) hC).trans_eq (mul_one C)
  have hJ : ‖phaseJet A b B' l p t‖ ≤ D := by
    apply (flowD_norm_bound_pointwise (fun q => block (leftAction (A q)) b) B'
      hbc (hB' p hp) hM (hnB p hp) (hnB' p hp) x₀ t).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (norm_nonneg x₀)
    rw [abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hVJ (z : H) : ‖valueJet A b B' l p t z‖ ≤ D*‖z‖ := by
    change ‖(phaseJet A b B' l p t z).1‖ ≤ D*‖z‖
    exact (norm_fst_le _).trans (((phaseJet A b B' l p t).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg z)))
  have hWJ (z : H) : ‖velocityJet A b B' l p t z‖ ≤ D*‖z‖ := by
    change ‖(phaseJet A b B' l p t z).2‖ ≤ D*‖z‖
    exact (norm_snd_le _).trans (((phaseJet A b B' l p t).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg z)))
  have hPJ : ‖slopeJet A b B' l p t‖ ≤ (1+C)*D := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) hD)
    intro z
    rw [slopeJet_apply]
    calc
      _ ≤ ‖velocityJet A b B' l p t z-slope (A p) b l t*valueJet A b B' l p t z‖*
          ‖Ring.inverse (operatorValue (A p) b l t)‖ := norm_mul_le _ _
      _ ≤ ‖velocityJet A b B' l p t z-slope (A p) b l t*valueJet A b B' l p t z‖*1 :=
        mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
      _ ≤ D*‖z‖+C*(D*‖z‖) := by
        rw [mul_one]
        exact (norm_sub_le _ _).trans (add_le_add (hWJ z)
          ((norm_mul_le _ _).trans (mul_le_mul hP (hVJ z) (norm_nonneg _) hC)))
      _ = (1+C)*D*‖z‖ := by ring
  exact ⟨hP.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hD)),hPJ.trans (le_add_of_nonneg_left hC)⟩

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Fintype ι] [Fintype κ] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_13
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_13
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_12_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_12
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_12_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_12
/-- Actual regular second-order transmission has the uniform C1 endpoint
estimate. Its full parameter derivative is genuine. The comparison constant
is selected before all histories; finite-time slope/jet bounds needed only
for justified differentiation are produced internally from positivity. -/
theorem actual_normalized_endpoint_C1
    (e : OrthonormalBasis ι ℝ E) (h : OrthonormalBasis κ ℝ H)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ J : ℝ,C ≤ J ∧ 0 ≤ J ∧
    ∀ (A : H → ℝ → E →L[ℝ] E) (b v : ℝ → ℝ)
      (K : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
      (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (B : H → ℝ → E →L[ℝ] E) (B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (S : Set H) (p : H) (M MA Mb M₀ l a T η : ℝ),
      IsOpen S → IsPreconnected S → p ∈ S →
      (∀ q ∈ S,Continuous (A q)) → Continuous b → Continuous v →
      (∀ q ∈ S,Continuous (K q)) →
      (∀ q ∈ S,∀ t z w,K q t z w=(0,A' q t z*w.1)) →
      (∀ q ∈ S,∀ t,HasFDerivAt (fun r => block (leftAction (A r)) b t) (K q t) q) →
      0 ≤ M → 0 ≤ MA → 0 ≤ Mb → 0 ≤ M₀ →
      (∀ q ∈ S,∀ t,‖block (leftAction (A q)) b t‖ ≤ M) →
      (∀ q ∈ S,∀ t,‖K q t‖ ≤ M) →
      (∀ q ∈ S,∀ t,‖A q t‖ ≤ MA) → (∀ t,|b t| ≤ Mb) →
      (∀ q ∈ S,∀ t w,0 ≤ inner ℝ w (A q t w)) →
      0 < l → 0 ≤ a → 0 < T → 0 ≤ η →
      (∀ q ∈ S,ContinuousOn (B q) (Icc (0:ℝ) 1)) →
      (∀ q ∈ S,ContinuousOn (B' q) (Icc (0:ℝ) 1)) →
      (∀ q ∈ S,∀ u ∈ Icc (0:ℝ) 1,HasFDerivAt (fun r => B r u) (B' q u) q) →
      (∀ q ∈ S,∀ u ∈ Icc (0:ℝ) 1,‖B q u‖ ≤ M₀) →
      (∀ q ∈ S,∀ u ∈ Icc (0:ℝ) 1,‖B' q u‖ ≤ M₀) →
      (∫ u in (0:ℝ)..1,‖B p u‖)+(∫ u in (0:ℝ)..1,‖B' p u‖) ≤ C →
      (∫ u in (0:ℝ)..1,‖orthogonalMatrix e
        (T • (slope (A p) b l (a+T*u)-v (a+T*u) • 1))-orthogonalMatrix e (B p u)‖) ≤ η →
      (∀ i,(∫ u in (0:ℝ)..1,‖orthogonalMatrix e (T • (slopeJet A b K l p (a+T*u) (h i)))-
        orthogonalMatrix e (B' p u (h i))‖) ≤ η) →
      let Z := fun q => Real.exp (-(∫ t in a..a+T,v t)) •
        (operatorValue (A q) b l (a+T)*Ring.inverse (operatorValue (A q) b l a))
      let W := fun q => flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q u)) 1 1
      max ‖Z p-W p‖ ‖fderiv ℝ Z p-fderiv ℝ W p‖ ≤ Real.exp (2*J+J*η)*(J*η) := by
  obtain ⟨J,hCJ,hJ,he⟩ := clipped_operator_endpoint_C1_of_matrix_ray_errors e h hC
  refine ⟨J,hCJ,hJ,?_⟩
  intro A b v K A' B B' S p M MA Mb M₀ l a T η hS hSc hp hA hb hv hK hKe hdK
    hM hMA hMb hM₀ hnK₀ hnK₁ hnA hnb hpos hl ha hT hη hB hB' hdB hnB hnB' hIB hI₀ hI₁
  dsimp only
  let F : H → ℝ → E →L[ℝ] E := fun q u => T • (slope (A q) b l (a+T*u)-v (a+T*u) • 1)
  let F' : H → ℝ → H →L[ℝ] E →L[ℝ] E := fun q u => T • slopeJet A b K l q (a+T*u)
  have htime (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : a+T*u ∈ Icc 0 (a+T) := by
    constructor <;> nlinarith [mul_nonneg hT.le hu.1,mul_le_mul_of_nonneg_left hu.2 hT.le]
  obtain ⟨N,hN,hn⟩ := actual_slope_jet_uniform_bound_on A b K S hA hb hK hM hMA hMb
    hnK₀ hnK₁ hnA hnb hpos (R := a+T) hl
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn (s := Icc (0:ℝ) (a+T)))
  let L := T*(N+max V 0*‖(1:E →L[ℝ] E)‖)+T*N+M₀
  have hV0 : 0 ≤ max V 0 := le_max_right _ _
  have hbaseL : 0 ≤ T*(N+max V 0*‖(1:E →L[ℝ] E)‖) := by positivity
  have hTN : 0 ≤ T*N := mul_nonneg hT.le hN
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hcn (q : H) (hq : q ∈ S) := actual_slope_jet_continuousOn A b K A' q
    (hA q hq) hb (hK q hq) (hKe q hq) hM hMA hMb (hnK₀ q hq) (hnK₁ q hq)
    (hnA q hq) hnb (hpos q hq) hl
  have hF (q : H) (hq : q ∈ S) : ContinuousOn (F q) (Icc (0:ℝ) 1) := by
    have hP := (hcn q hq).1.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => (htime u hu).1)
    exact (hP.sub ((hv.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.smul
      (continuousOn_const (c := (1:E →L[ℝ] E))))).const_smul T
  have hF' (q : H) (hq : q ∈ S) : ContinuousOn (F' q) (Icc (0:ℝ) 1) :=
    ((hcn q hq).2.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => (htime u hu).1)).const_smul T
  have hnF (q : H) (hq : q ∈ S) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖F q u‖ ≤ L := by
    have hval := (hn q hq _ (htime u hu)).1
    have hvu : ‖v (a+T*u)‖ ≤ max V 0 := (hV _ (htime u hu)).trans (le_max_left _ _)
    calc
      _ = T*‖slope (A q) b l (a+T*u)-v (a+T*u) • (1:E →L[ℝ] E)‖ := by
        simp only [F,norm_smul,Real.norm_eq_abs,abs_of_pos hT]
      _ ≤ T*(N+max V 0*‖(1:E →L[ℝ] E)‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hval (by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right hvu (norm_nonneg _)))) hT.le
      _ ≤ L := by dsimp [L] <;> linarith
  have hnF' (q : H) (hq : q ∈ S) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖F' q u‖ ≤ L := by
    calc
      _ = T*‖slopeJet A b K l q (a+T*u)‖ := by simp only [F',norm_smul,Real.norm_eq_abs,abs_of_pos hT]
      _ ≤ T*N := mul_le_mul_of_nonneg_left (hn q hq _ (htime u hu)).2 hT.le
      _ ≤ L := by dsimp [L] <;> linarith
  have hM₀L : M₀ ≤ L := by dsimp [L] <;> linarith
  have hh := he F B F' B' S p L η hS hSc hp hF hB hF' hB'
    (fun q hq u hu => actual_normalized_slope_hasFDerivAt A b v K hS hSc hA hb hK hdK
      hM hMA hMb hnK₀ hnK₁ hnA hnb hpos hl hq ha hT.le hu.1)
    hdB hL hη hnF (fun q hq u hu => (hnB q hq u hu).trans hM₀L) hnF'
    (fun q hq u hu => (hnB' q hq u hu).trans hM₀L) hIB hI₀ hI₁
  let Z := fun q => Real.exp (-(∫ t in a..a+T,v t)) •
    (operatorValue (A q) b l (a+T)*Ring.inverse (operatorValue (A q) b l a))
  let Z₀ := fun q => flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (F q (clip01 u))) 1 1
  have hZZ : ∀ q ∈ S,Z q=Z₀ q := fun q hq =>
    actual_normalized_value_endpoint (hA q hq) hb hMA hMb (hnA q hq) hnb (hpos q hq)
      hl ha hT.le (fun _ _ => hv.continuousAt) hv.stronglyMeasurable
  have heq : Z =ᶠ[nhds p] Z₀ := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact hZZ q hq
  have hi : (fun q => flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q (clip01 u))) 1 1)=
      (fun q => flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q u)) 1 1) := by
    funext q
    exact flow_clip01_endpoint (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q u)) 1
  change max ‖Z₀ p-flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B p (clip01 u))) 1 1‖
    ‖fderiv ℝ Z₀ p-fderiv ℝ (fun q => flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q (clip01 u))) 1 1) p‖ ≤ _ at hh
  rw [← hZZ p hp,← heq.fderiv_eq,hi,congrFun hi p] at hh
  exact hh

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Fintype ι] [Fintype κ] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_14
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_14
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_13_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_13
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_13_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_13
/-- Physical-time Frobenius L1 VALUE and basis-ray JET errors imply the
uniform C1 estimate for the ACTUAL second-order transmission. The complete
scalar baseline is removed; no pulse-duration factor is introduced. -/
theorem actual_physical_endpoint_C1
    (e : OrthonormalBasis ι ℝ E) (h : OrthonormalBasis κ ℝ H)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ J : ℝ,C ≤ J ∧ 0 ≤ J ∧
    ∀ (A : H → ℝ → E →L[ℝ] E) (b v : ℝ → ℝ)
      (K : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
      (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (B : H → ℝ → E →L[ℝ] E) (B' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
      (S : Set H) (p : H) (M MA Mb M₀ l a T η : ℝ),
      IsOpen S → IsPreconnected S → p ∈ S →
      (∀ q ∈ S,Continuous (A q)) → Continuous b → Continuous v →
      (∀ q ∈ S,Continuous (K q)) →
      (∀ q ∈ S,∀ t z w,K q t z w=(0,A' q t z*w.1)) →
      (∀ q ∈ S,∀ t,HasFDerivAt (fun r => block (leftAction (A r)) b t) (K q t) q) →
      0 ≤ M → 0 ≤ MA → 0 ≤ Mb → 0 ≤ M₀ →
      (∀ q ∈ S,∀ t,‖block (leftAction (A q)) b t‖ ≤ M) →
      (∀ q ∈ S,∀ t,‖K q t‖ ≤ M) →
      (∀ q ∈ S,∀ t,‖A q t‖ ≤ MA) → (∀ t,|b t| ≤ Mb) →
      (∀ q ∈ S,∀ t w,0 ≤ inner ℝ w (A q t w)) →
      0 < l → 0 ≤ a → 0 < T → 0 ≤ η →
      (∀ q ∈ S,ContinuousOn (B q) (Icc (0:ℝ) 1)) →
      (∀ q ∈ S,ContinuousOn (B' q) (Icc (0:ℝ) 1)) →
      (∀ q ∈ S,∀ u ∈ Icc (0:ℝ) 1,HasFDerivAt (fun r => B r u) (B' q u) q) →
      (∀ q ∈ S,∀ u ∈ Icc (0:ℝ) 1,‖B q u‖ ≤ M₀) →
      (∀ q ∈ S,∀ u ∈ Icc (0:ℝ) 1,‖B' q u‖ ≤ M₀) →
      (∫ u in (0:ℝ)..1,‖B p u‖)+(∫ u in (0:ℝ)..1,‖B' p u‖) ≤ C →
      (∫ t in a..a+T,‖orthogonalMatrix e (slope (A p) b l t)-
        orthogonalMatrix e (v t • 1+T⁻¹ • B p (T⁻¹*(t-a)))‖) ≤ η →
      (∀ i,(∫ t in a..a+T,‖orthogonalMatrix e (slopeJet A b K l p t (h i))-
        orthogonalMatrix e (T⁻¹ • B' p (T⁻¹*(t-a)) (h i))‖) ≤ η) →
      let Z := fun q => Real.exp (-(∫ t in a..a+T,v t)) •
        (operatorValue (A q) b l (a+T)*Ring.inverse (operatorValue (A q) b l a))
      let W := fun q => flow (fun u => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (B q u)) 1 1
      max ‖Z p-W p‖ ‖fderiv ℝ Z p-fderiv ℝ W p‖ ≤ Real.exp (2*J+J*η)*(J*η) := by
  obtain ⟨J,hCJ,hJ,he⟩ := actual_normalized_endpoint_C1 e h hC
  refine ⟨J,hCJ,hJ,?_⟩
  intro A b v K A' B B' S p M MA Mb M₀ l a T η hS hSc hp hA hb hv hK hKe hdK
    hM hMA hMb hM₀ hnK₀ hnK₁ hnA hnb hpos hl ha hT hη hB hB' hdB hnB hnB' hIB hI₀ hI₁
  apply he A b v K A' B B' S p M MA Mb M₀ l a T η hS hSc hp hA hb hv hK hKe hdK
    hM hMA hMb hM₀ hnK₀ hnK₁ hnA hnb hpos hl ha hT hη hB hB' hdB hnB hnB' hIB
  · calc
      _ = ∫ t in a..a+T,‖orthogonalMatrix e (slope (A p) b l t)-
          orthogonalMatrix e (v t • (1:E →L[ℝ] E)+T⁻¹ • B p (T⁻¹*(t-a)))‖ :=
        normalized_matrix_integral (orthogonalMatrix e) (slope (A p) b l) (B p) v 1 a hT
      _ ≤ η := hI₀
  · intro i
    have hi := normalized_matrix_integral (orthogonalMatrix e)
      (fun t => slopeJet A b K l p t (h i)) (fun u => B' p u (h i)) (fun _ => 0) 0 a hT
    simp only [zero_smul,sub_zero,zero_add] at hi
    exact hi.le.trans (hI₁ i)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_InsertedWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff
variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι]

/-- The full parameter jet of the true nonlinear family, not a formal
linearized coefficient supplied as an assumption. -/
lemma nonlinearPacket_hasFDerivAt (r : ℝ) (b : E) (D : ι → E) (q : ι → H → ℝ)
    (q' : ι → H →L[ℝ] ℝ) (x : H) (hq : ∀ j,HasFDerivAt (q j) (q' j) x)
    (hne : ∀ j,q j x ≠ 0) :
    HasFDerivAt (fun y => nonlinearPacket r b D (fun j => q j y))
      (∑ j,(q' j).smulRight (PulseTaylor.angularD r b (D j) (q j x))) x := by
  have hj (j : ι) : HasFDerivAt (fun y => PulseTaylor.angular r b (D j) (q j y)-b)
      ((q' j).smulRight (PulseTaylor.angularD r b (D j) (q j x))) x := by
    have he := ((PulseTaylor.angular_hasDerivAt r b (D j) (hne j)).hasFDerivAt.comp x (hq j)).sub_const b
    convert he using 1 <;> first | (with_reducible_and_instances rfl) | (ext z <;> simp)
  simpa only [nonlinearPacket, Pi.add_apply, Finset.sum_apply] using
    (HasFDerivAt.sum (u := Finset.univ) fun j _ => hj j).const_add b

end HarmonicCounterexample.FiniteControl.SmoothWord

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff

/-- A fixed amplitude bound gives positive stretches for all sufficiently
long physical packets. The threshold is chosen before the amplitudes and
before any incoming ODE history. -/
theorem packetStretch_uniform_positive (n : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (a : Fin n → ℝ) (U T : ℝ),0 ≤ U →
      (∀ j,|a j| ≤ U) → 0 < T → 2*C*U ≤ T → ∀ t j,
      packetStretch a T t j ∈ Icc (1/2:ℝ) (3/2) := by
  classical
  choose Cs hCs hb using fun j : Fin n => packet_functions_bounded j
  let S : ℝ := ∑ j : Fin n,Cs j
  let C : ℝ := duration n*S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hCs j)
  have hC : 0 ≤ C := mul_nonneg (duration_pos n).le hS
  refine ⟨C,hC,?_⟩
  intro a U T hU ha hT hlong t j
  have hjS : Cs j ≤ S := Finset.single_le_sum (fun k _ => hCs k) (Finset.mem_univ j)
  have hbS : |bump j (duration n*t)| ≤ S := (hb j _).1.trans hjS
  have hn : duration n*(|a j| * |bump j (duration n*t)|) ≤ C*U := by
    calc
      _ ≤ duration n*(U*S) := mul_le_mul_of_nonneg_left
        (mul_le_mul (ha j) hbS (abs_nonneg _) hU) (duration_pos n).le
      _ = C*U := by dsimp [C] <;> ring
  have hsmall : |T⁻¹*duration n*(a j*bump j (duration n*t))| ≤ (1/2:ℝ) := by
    calc
      _ = (duration n*(|a j| * |bump j (duration n*t)|))/T := by
        rw [abs_mul,abs_mul,abs_mul,abs_inv,abs_of_pos hT,abs_of_pos (duration_pos n)]
        ring
      _ ≤ (C*U)/T := div_le_div_of_nonneg_right hn hT.le
      _ ≤ 1/2 := (div_le_iff₀ hT).2 (by linarith)
  have hh := abs_le.1 hsmall
  dsimp [packetStretch]
  constructor <;> linarith

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

lemma packetStretch_hasFDerivAt (a : Fin n → H → ℝ) (a' : Fin n → H →L[ℝ] ℝ)
    {x : H} (ha : ∀ j,HasFDerivAt (a j) (a' j) x) (T t : ℝ) (j : Fin n) :
    HasFDerivAt (fun y => packetStretch (fun k => a k y) T t j)
      ((T⁻¹*duration n*bump j (duration n*t)) • a' j) x := by
  have hh := ((ha j).mul_const (bump j (duration n*t))).const_mul (T⁻¹*duration n)
  convert hh.const_add 1 using 1 <;> first | (with_reducible_and_instances rfl) | (ext z <;> simp [packetStretch,mul_assoc,mul_comm,mul_left_comm])

/-- The endpoint family uses the genuine Frechet derivative of the smooth
nonlinear angular coefficient, including parameter variation in the packets. -/
lemma nonlinearBergerWord_hasFDerivAt (r : ℝ) (b : E) (D : Fin n → E)
    (a : Fin n → H → ℝ) (a' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (a j) (a' j) x) (T t : ℝ)
    (hne : ∀ j,packetStretch (fun k => a k x) T t j ≠ 0) :
    HasFDerivAt (fun y => nonlinearBergerWord r b D (fun j => a j y) T t)
      (∑ j : Fin n,((T⁻¹*duration n*bump j (duration n*t)) • a' j).smulRight
        (PulseTaylor.angularD r b (D j) (packetStretch (fun k => a k x) T t j))) x :=
  nonlinearPacket_hasFDerivAt r b D
    (fun j y => packetStretch (fun k => a k y) T t j)
    (fun j => (T⁻¹*duration n*bump j (duration n*t)) • a' j) x
    (packetStretch_hasFDerivAt a a' ha T t) hne

end HarmonicCounterexample.FiniteControl.SmoothWord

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_1
/-- Each actual finite pulse is nonnegative for every vector. Positivity
is inherited from exact disjoint-support reduction to the source angular
formula, including the round gaps. -/
lemma nonlinearBergerWord_nonneg {n : ℕ} (r B : ℝ) (D : Fin n → E →L[ℝ] E)
    (a : Fin n → ℝ) (T t : ℝ) (d : Fin n)
    (hd : ∀ j,j ≠ d → bump j (duration n*t)=0)
    (hq : 0 ≤ packetStretch a T t d)
    (hD : ∀ j x,inner ℝ x (D j x) ≤ 0)
    (hBD : ∀ j x,-(B*‖x‖^2) ≤ inner ℝ x (D j x)) (x : E) :
    0 ≤ inner ℝ x (nonlinearBergerWord r (B • (1:E →L[ℝ] E)) D a T t x) := by
  rw [nonlinearBergerWord_selected r (B • (1:E →L[ℝ] E)) D a T t d hd]
  rw [packetStretch_selected a T t d hd] at hq
  exact berger_angular_nonneg r B _ (D d) hq (hD d) (hBD d) x

end HarmonicCounterexample.FiniteControl.SmoothWord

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

lemma insertWord_before (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ) (hT : 0 < T) (ht : t ≤ a) :
    insertWord history α r b D amps a T t=history t := by
  have hu : (t-a)/T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hT.le
  have he := nonlinearBergerWord_round_before r b D amps T ((t-a)/T)
    (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (duration_pos n).le hu) (by norm_num))
  simp only [insertWord,he,sub_self,smul_zero,add_zero]

lemma insertWord_after (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ) (hT : 0 < T) (ht : a+T ≤ t) :
    insertWord history α r b D amps a T t=history t := by
  have hu : 1 ≤ (t-a)/T := (le_div_iff₀ hT).2 (by linarith)
  have hu' : duration n ≤ duration n*((t-a)/T) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (duration_pos n).le
  have he := nonlinearBergerWord_round_after r b D amps T ((t-a)/T)
    (lt_of_lt_of_le (by simp [duration]) hu')
  simp only [insertWord,he,sub_self,smul_zero,add_zero]

lemma insertWord_on_round (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ)
    (hround : history t=α t • b) :
    insertWord history α r b D amps a T t=
      α t • nonlinearBergerWord r b D amps T ((t-a)/T) := by
  simp only [insertWord,hround,smul_sub]
  abel

lemma insertWord_smooth (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T : ℝ)
    (hh : ContDiff ℝ ∞ history) (hα : ContDiff ℝ ∞ α)
    (hq : ∀ j t,packetStretch amps T t j ≠ 0) :
    ContDiff ℝ ∞ (insertWord history α r b D amps a T) := by
  exact hh.add (hα.smul (((nonlinearBergerWord_smooth r b D amps T hq).comp
    ((contDiff_id.sub contDiff_const).div_const T)).sub contDiff_const))

end HarmonicCounterexample.FiniteControl.SmoothWord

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_2
lemma insertWord_nonneg {n : ℕ} (history : ℝ → E →L[ℝ] E) (α : ℝ → ℝ)
    (r B : ℝ) (D : Fin n → E →L[ℝ] E) (amps : Fin n → ℝ)
    (a T : ℝ) (hT : 0 < T)
    (hh : ∀ t x,0 ≤ inner ℝ x (history t x))
    (hα : ∀ t ∈ Icc a (a+T),0 ≤ α t)
    (hr : ∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E)))
    (hw : ∀ t x,0 ≤ inner ℝ x (nonlinearBergerWord r (B • (1:E →L[ℝ] E)) D amps T t x)) :
    ∀ t x,0 ≤ inner ℝ x (insertWord history α r (B • (1:E →L[ℝ] E)) D amps a T t x) := by
  intro t x
  by_cases h₀ : t ≤ a
  · rw [insertWord_before history α r (B • (1:E →L[ℝ] E)) D amps a T t hT h₀]
    exact hh t x
  by_cases h₁ : a+T ≤ t
  · rw [insertWord_after history α r (B • (1:E →L[ℝ] E)) D amps a T t hT h₁]
    exact hh t x
  have ht : t ∈ Icc a (a+T) := ⟨(lt_of_not_ge h₀).le,(lt_of_not_ge h₁).le⟩
  rw [insertWord_on_round history α r (B • (1:E →L[ℝ] E)) D amps a T t (hr t ht)]
  simp only [smul_apply,inner_smul_right]
  exact mul_nonneg (hα t ht) (hw _ x)

end HarmonicCounterexample.FiniteControl.SmoothWord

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The history insertion has the genuine full parameter derivative of the
nonlinear Berger coefficient; the preceding history is not differentiated. -/
lemma insertWord_hasFDerivAt (history : ℝ → E) (α : ℝ → ℝ)
    (r : ℝ) (b : E) (D : Fin n → E) (amps : Fin n → H → ℝ)
    (amps' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (amps j) (amps' j) x) (a T t : ℝ)
    (hne : ∀ j,packetStretch (fun k => amps k x) T ((t-a)/T) j ≠ 0) :
    HasFDerivAt (fun y => insertWord history α r b D (fun j => amps j y) a T t)
      (α t • ∑ j : Fin n,
        ((T⁻¹*duration n*bump j (duration n*((t-a)/T))) • amps' j).smulRight
          (PulseTaylor.angularD r b (D j)
            (packetStretch (fun k => amps k x) T ((t-a)/T) j))) x := by
  exact (((nonlinearBergerWord_hasFDerivAt r b D amps amps' ha T ((t-a)/T) hne).sub_const b).const_smul (α t)).const_add (history t)

end HarmonicCounterexample.FiniteControl.SmoothWord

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_16
lemma block_parameter_jet_exists {A : H → ℝ → E →L[ℝ] E}
    {A' : H →L[ℝ] E →L[ℝ] E} {x : H} (b : ℝ → ℝ) (t : ℝ)
    (hA : HasFDerivAt (fun q => A q t) A' x) :
    ∃ K : H →L[ℝ] (E×E →L[ℝ] E×E),
      HasFDerivAt (fun q => block (A q) b t) K x ∧
      ∀ h w,K h w=(0,A' h w.1) := by
  have hi := hA.clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst ℝ E E) x)
  have hh := hi.sub_const (b t • ContinuousLinearMap.snd ℝ E E)
  have hj := (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E E) x).clm_comp hh
  have hk := hj.const_add ((ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E))
  have he : (fun q => block (A q) b t) =
      (fun q => (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) +
        (ContinuousLinearMap.inr ℝ E E).comp
          ((A q t).comp (ContinuousLinearMap.fst ℝ E E) - b t • ContinuousLinearMap.snd ℝ E E)) :=
    funext fun q => block_eq (A q) b t
  rw [← he] at hk
  refine ⟨_,hk,?_⟩
  intro h w
  simp [ContinuousLinearMap.compL_apply]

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_17
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_15_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_15_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_15_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_15_r46a521_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
/-- The precise phase derivative required by the actual endpoint estimates is
produced from differentiation of the angular coefficient. -/
lemma operator_block_parameter_jet_exists {A : H → ℝ → E →L[ℝ] E}
    {A' : H →L[ℝ] E →L[ℝ] E} {x : H} (b : ℝ → ℝ) (t : ℝ)
    (hA : HasFDerivAt (fun q => A q t) A' x) :
    ∃ K : H →L[ℝ] (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ]
       ((E →L[ℝ] E)×(E →L[ℝ] E))),
      HasFDerivAt (fun q => block (leftAction (A q)) b t) K x ∧
      ∀ h w,K h w=(0,A' h*w.1) := by
  have hleft : HasFDerivAt (fun q => leftAction (A q) t)
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).comp A') x :=
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).hasFDerivAt.comp x hA
  obtain ⟨K,hK,he⟩ := block_parameter_jet_exists b t hleft
  exact ⟨K,hK,he⟩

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.PulseTaylor
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma angularD_comp_smooth (r : ℝ) (b D : E) {q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hne : ∀ t,q t ≠ 0) :
    ContDiff ℝ ∞ (fun t => angularD r b D (q t)) := by
  exact ((contDiff_const.mul (hq.rpow_const_of_ne hne)).smul contDiff_const).add
    (((contDiff_const.mul (hq.rpow_const_of_ne hne)).sub
      (contDiff_const.mul (hq.rpow_const_of_ne hne))).smul contDiff_const)

end HarmonicCounterexample.PulseTaylor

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
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped BigOperators ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The actual full coefficient jet is smooth in time, including the round
collars where the discrete angular selector changes. -/
lemma nonlinearBergerWord_jet_smooth (r : ℝ) (b : E) (D : Fin n → E)
    (amps : Fin n → ℝ) (amps' : Fin n → H →L[ℝ] ℝ) (T : ℝ)
    (hne : ∀ j t,packetStretch amps T t j ≠ 0) :
    ContDiff ℝ ∞ (fun t => ∑ j : Fin n,
      ((T⁻¹*duration n*bump j (duration n*t)) • amps' j).smulRight
        (PulseTaylor.angularD r b (D j) (packetStretch amps T t j))) := by
  apply ContDiff.sum
  intro j _
  apply ContDiff.smulRight
  · exact (contDiff_const.mul ((bump_smooth j).comp (contDiff_const.mul contDiff_id))).smul contDiff_const
  · exact PulseTaylor.angularD_comp_smooth r b (D j) (packetStretch_smooth amps T j) (hne j)

lemma insertWord_actual_jet_smooth (history : ℝ → E) (α : ℝ → ℝ)
    (hα : ContDiff ℝ ∞ α) (r : ℝ) (b : E) (D : Fin n → E)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (amps j) (amps' j) x) (a T : ℝ)
    (hne : ∀ j t,packetStretch (fun k => amps k x) T t j ≠ 0) :
    ContDiff ℝ ∞ (fun t => fderiv ℝ
      (fun y => insertWord history α r b D (fun j => amps j y) a T t) x) := by
  have he : (fun t => fderiv ℝ
      (fun y => insertWord history α r b D (fun j => amps j y) a T t) x)=
      (fun t => α t • ∑ j : Fin n,
        ((T⁻¹*duration n*bump j (duration n*((t-a)/T))) • amps' j).smulRight
          (PulseTaylor.angularD r b (D j)
            (packetStretch (fun k => amps k x) T ((t-a)/T) j))) := by
    funext t
    exact (insertWord_hasFDerivAt history α r b D amps amps' ha a T t (fun j => hne j _)).fderiv
  rw [he]
  exact hα.smul ((nonlinearBergerWord_jet_smooth r b D (fun k => amps k x) amps' T hne).comp
    ((contDiff_id.sub contDiff_const).div_const T))

end HarmonicCounterexample.FiniteControl.SmoothWord

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_EndpointBounds
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.PulseTaylor
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform value and derivative bounds on the fixed positive stretch interval.
These are bounds for the actual nonlinear Berger formula. -/
theorem angular_uniform_bounds (r : ℝ) (b D : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (1/2:ℝ) (3/2),
      ‖angular r b D q-b‖ ≤ C*|q-1| ∧ ‖angularD r b D q‖ ≤ C := by
  obtain ⟨C,hC,hest⟩ := angular_remainder r b D
  refine ⟨C+‖r • b+D‖,add_nonneg hC (norm_nonneg _),?_⟩
  intro q hq
  have hq₁ : |q-1| ≤ 1 := (abs_le.2 ⟨by linarith [hq.1],by linarith [hq.2]⟩)
  have hq₂ : (q-1)^2 ≤ |q-1| := by
    nlinarith [sq_abs (q-1),mul_le_mul_of_nonneg_left hq₁ (abs_nonneg (q-1))]
  obtain ⟨hv,hd⟩ := hest q hq
  constructor
  · calc
      ‖angular r b D q-b‖ ≤ ‖angular r b D q-b-(q-1) • (r • b+D)‖+
          ‖(q-1) • (r • b+D)‖ := norm_le_norm_sub_add _ _
      _ ≤ C*(q-1)^2+|q-1| *‖r • b+D‖ := by
        simpa only [norm_smul,Real.norm_eq_abs] using add_le_add hv (le_refl ‖(q-1) • (r • b+D)‖)
      _ ≤ (C+‖r • b+D‖)*|q-1| := by nlinarith [mul_le_mul_of_nonneg_left hq₂ hC]
  · calc
      ‖angularD r b D q‖ ≤ ‖angularD r b D q-(r • b+D)‖+‖r • b+D‖ := norm_le_norm_sub_add _ _
      _ ≤ C*|q-1|+‖r • b+D‖ := add_le_add hd le_rfl
      _ ≤ C+‖r • b+D‖ := by nlinarith [mul_le_mul_of_nonneg_left hq₁ hC]

end HarmonicCounterexample.PulseTaylor

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The finite C1 amplitude family has one bound on its compact parameter set;
no incoming metric or regular-solution history occurs in this choice. -/
lemma compact_amplitude_jet_bound {K : Set H} (hK : IsCompact K)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ U : ℝ,0 ≤ U ∧ ∀ x ∈ K,∀ j,|amps j x| ≤ U ∧ ‖amps' j x‖ ≤ U := by
  classical
  choose C hC using fun j => hK.exists_bound_of_continuousOn (hc j)
  choose D hD using fun j => hK.exists_bound_of_continuousOn (hd j)
  let U := ∑ j : Fin n,max (max (C j) (D j)) 0
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨U,hU,?_⟩
  intro x hx j
  have hj : max (max (C j) (D j)) 0 ≤ U :=
    Finset.single_le_sum (f := fun j : Fin n => max (max (C j) (D j)) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
  have hac : |amps j x| ≤ C j := by simpa only [Real.norm_eq_abs] using hC j x hx
  exact ⟨hac.trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hj)),
    (hD j x hx).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hj))⟩

/-- Quantitative compact-ball-ready C1 bounds for the nonlinear word on ALL
of the time axis. The constants precede amplitudes, parameter jets, and duration. -/
theorem nonlinearBergerWord_uniform_C1_bound (r : ℝ) (b : E) (D : Fin n → E) :
    ∃ C₀ C : ℝ,0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (amps : Fin n → ℝ) (jets : Fin n → H →L[ℝ] ℝ) (U T : ℝ),
        0 ≤ U → (∀ j,|amps j| ≤ U) → (∀ j,‖jets j‖ ≤ U) →
        0 < T → 2*C₀*U ≤ T → ∀ t,
        ‖nonlinearBergerWord r b D amps T t-b‖ ≤ C*U/T ∧
        ‖∑ j : Fin n,((T⁻¹*duration n*bump j (duration n*t)) • jets j).smulRight
          (PulseTaylor.angularD r b (D j) (packetStretch amps T t j))‖ ≤ C*U/T := by
  classical
  obtain ⟨C₀,hC₀,hpos⟩ := packetStretch_uniform_positive n
  choose B hB hb using fun j : Fin n => packet_functions_bounded j
  choose K hK hk using fun j : Fin n => PulseTaylor.angular_uniform_bounds r b (D j)
  let C := ∑ j : Fin n,duration n*B j*K j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (duration_pos n).le (hB j)) (hK j))
  refine ⟨C₀,C,hC₀,hC,?_⟩
  intro amps jets U T hU ha hj hT hlong t
  have hq (j : Fin n) := hpos amps U T hU ha hT hlong t j
  have hsmall (j : Fin n) : |packetStretch amps T t j-1| ≤ duration n*B j*U/T := by
    calc
      _ = duration n*|bump j (duration n*t)| *|amps j|/T := by
        simp only [packetStretch,add_sub_cancel_left,abs_mul,abs_inv,
          abs_of_pos hT,abs_of_pos (duration_pos n)]
        ring
      _ ≤ duration n*B j*U/T := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j _).1 (duration_pos n).le)
          (ha j) (abs_nonneg _) (mul_nonneg (duration_pos n).le (hB j))
  have hend : (∑ j : Fin n,(duration n*B j*K j)*U/T)=C*U/T := by
    rw [← Finset.sum_div,← Finset.sum_mul]
  constructor
  · have he : nonlinearBergerWord r b D amps T t-b =
        ∑ j : Fin n,(PulseTaylor.angular r b (D j) (packetStretch amps T t j)-b) := by
      simp only [nonlinearBergerWord,nonlinearPacket,add_sub_cancel_left]
    rw [he]
    calc
      _ ≤ ∑ j : Fin n,‖PulseTaylor.angular r b (D j) (packetStretch amps T t j)-b‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,(duration n*B j*K j)*U/T := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ K j*|packetStretch amps T t j-1| := (hk j _ (hq j)).1
          _ ≤ K j*(duration n*B j*U/T) := mul_le_mul_of_nonneg_left (hsmall j) (hK j)
          _ = (duration n*B j*K j)*U/T := by ring
      _ = C*U/T := hend
  · calc
      _ ≤ ∑ j : Fin n,‖((T⁻¹*duration n*bump j (duration n*t)) • jets j).smulRight
          (PulseTaylor.angularD r b (D j) (packetStretch amps T t j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,(duration n*B j*K j)*U/T := by
        apply Finset.sum_le_sum
        intro j _
        rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_eq_abs,
          abs_mul,abs_mul,abs_inv,abs_of_pos hT,abs_of_pos (duration_pos n)]
        have hw : T⁻¹*duration n*|bump j (duration n*t)| *‖jets j‖ ≤
            T⁻¹*duration n*B j*U :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hb j _).1 (mul_nonneg (inv_nonneg.2 hT.le) (duration_pos n).le))
            (hj j) (norm_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.2 hT.le) (duration_pos n).le) (hB j))
        calc
          _ ≤ (T⁻¹*duration n*B j*U)*K j :=
            mul_le_mul hw (hk j _ (hq j)).2 (norm_nonneg _) (mul_nonneg
              (mul_nonneg (mul_nonneg (inv_nonneg.2 hT.le) (duration_pos n).le) (hB j)) hU)
          _ = (duration n*B j*K j)*U/T := by ring
      _ = C*U/T := hend

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- One parameter-ball bound for the actual inserted coefficient and its actual
Frechet derivative. Both constants are fixed before ALL histories and time shifts. -/
theorem insertWord_compact_C1_bound {K : Set H} (hK : IsCompact K)
    (r : ℝ) (b : E) (D : Fin n → E)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ C : ℝ,1 ≤ T₀ ∧ 0 ≤ C ∧ ∀ T ≥ T₀,∀ x ∈ K,
      (∀ j t,packetStretch (fun i => amps i x) T t j ∈ Icc (1/2:ℝ) (3/2)) ∧
      ∀ (history : ℝ → E) (α : ℝ → ℝ) (M a : ℝ),0 ≤ M →
        (∀ t,|α t| ≤ M) → ∀ t,
        ‖insertWord history α r b D (fun i => amps i x) a T t-history t‖ ≤ M*C/T ∧
        ‖fderiv ℝ (fun y => insertWord history α r b D (fun i => amps i y) a T t) x‖ ≤ M*C/T := by
  obtain ⟨U,hU,hbound⟩ := compact_amplitude_jet_bound hK amps amps' hc hd
  obtain ⟨C₀,C,hC₀,hC,hest⟩ := nonlinearBergerWord_uniform_C1_bound (H := H) r b D
  obtain ⟨P,hP,hpos⟩ := packetStretch_uniform_positive n
  let T₀ := max 1 (max (2*C₀*U) (2*P*U))
  refine ⟨T₀,C*U,le_max_left _ _,mul_nonneg hC hU,?_⟩
  intro T hT x hx
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hl₀ : 2*C₀*U ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hl₁ : 2*P*U ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have has (j : Fin n) := (hbound x hx j).1
  have hjs (j : Fin n) := (hbound x hx j).2
  have hq (j : Fin n) (t : ℝ) := hpos (fun i => amps i x) U T hU has hTpos hl₁ t j
  refine ⟨hq,?_⟩
  intro history α M a hM hα t
  have he := hest (fun i => amps i x) (fun i => amps' i x) U T hU has hjs hTpos hl₀ ((t-a)/T)
  have hne (j : Fin n) : packetStretch (fun i => amps i x) T ((t-a)/T) j ≠ 0 := by
    have := (hq j ((t-a)/T)).1
    linarith
  constructor
  · change ‖history t+α t • (nonlinearBergerWord r b D (fun i => amps i x) T ((t-a)/T)-b)-history t‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ M*(C*U/T) := mul_le_mul (hα t) he.1 (norm_nonneg _) hM
      _ = M*(C*U)/T := by ring
  · rw [(insertWord_hasFDerivAt history α r b D amps (fun i => amps' i x)
      (ha x hx) a T t hne).fderiv,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ M*(C*U/T) := mul_le_mul (hα t) he.2 (norm_nonneg _) hM
      _ = M*(C*U)/T := by ring

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_18
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_18
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_16
lemma block_actual_fderiv_coeff {A : H → ℝ → E →L[ℝ] E} {x : H}
    (b : ℝ → ℝ) (t : ℝ) (hA : DifferentiableAt ℝ (fun q => A q t) x) :
    HasFDerivAt (fun q => block (leftAction (A q)) b t)
      (phaseCoefficientInjection.comp (fderiv ℝ (fun q => A q t) x)) x := by
  obtain ⟨K,hK,he⟩ := operator_block_parameter_jet_exists b t hA.hasFDerivAt
  have hEq : K=phaseCoefficientInjection.comp (fderiv ℝ (fun q => A q t) x) := by
    apply ContinuousLinearMap.ext
    intro h
    apply ContinuousLinearMap.ext
    intro w
    exact he h w
  rwa [hEq] at hK

lemma block_actual_fderiv_smooth {A : H → ℝ → E →L[ℝ] E} {x : H}
    (b : ℝ → ℝ) (hA : ∀ t,DifferentiableAt ℝ (fun q => A q t) x)
    (hs : ContDiff ℝ ∞ (fun t => fderiv ℝ (fun q => A q t) x)) :
    ContDiff ℝ ∞ (fun t => fderiv ℝ (fun q => block (leftAction (A q)) b t) x) := by
  have he : (fun t => fderiv ℝ (fun q => block (leftAction (A q)) b t) x)=
      (fun t => phaseCoefficientInjection.comp (fderiv ℝ (fun q => A q t) x)) := by
    funext t
    exact (block_actual_fderiv_coeff b t (hA t)).fderiv
  rw [he]
  exact (contDiff_const.clm_comp hs)

lemma operator_phase_jet_norm_le (A' : H →L[ℝ] E →L[ℝ] E)
    (K : H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (hK : ∀ h w,K h w=(0,A' h*w.1)) : ‖K‖ ≤ ‖A'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [hK h w,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact (norm_mul_le _ _).trans (mul_le_mul (A'.le_opNorm h) (norm_fst_le w)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma block_actual_fderiv_norm {A : H → ℝ → E →L[ℝ] E} {x : H}
    (b : ℝ → ℝ) (t : ℝ) (hA : DifferentiableAt ℝ (fun q => A q t) x) :
    ‖fderiv ℝ (fun q => block (leftAction (A q)) b t) x‖ ≤
      ‖fderiv ℝ (fun q => A q t) x‖ := by
  rw [(block_actual_fderiv_coeff b t hA).fderiv]
  exact operator_phase_jet_norm_le _ _ (fun h w => rfl)

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} [NeZero n]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_19
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_19
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_17
/-- All global coefficient/phase regularity and bounds for a new pulse over
a fixed compact parameter ball, produced by the actual Berger formula.
The duration threshold precedes the incoming history and its time origin. -/
theorem actual_insertWord_compact_producer {K : Set H} (hK : IsCompact K)
    (r B : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ C : ℝ,1 ≤ T₀ ∧ 0 ≤ C ∧ ∀ T ≥ T₀,
    ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (M MH a : ℝ),
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → 0 ≤ M → 0 ≤ MH →
      (∀ t,|α t| ≤ M) → (∀ t,‖history t‖ ≤ MH) →
      (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),0 ≤ α t) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let A' := fun x t => fderiv ℝ (fun y => A y t) x
      let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
      ∀ x ∈ K,
      ContDiff ℝ ∞ (A x) ∧ ContDiff ℝ ∞ (A' x) ∧ ContDiff ℝ ∞ (P' x) ∧
      (∀ t,HasFDerivAt (fun y => A y t) (A' x t) x) ∧
      (∀ t,HasFDerivAt (fun y => block (leftAction (A y)) b t) (P' x t) x) ∧
      (∀ t u w,P' x t u w=(0,A' x t u*w.1)) ∧
      (∀ t v,0 ≤ inner ℝ v (A x t v)) ∧
      (∀ t,‖A x t‖ ≤ MH+M*C) ∧
      (∀ t,‖A' x t‖ ≤ M*C/T) ∧ (∀ t,‖P' x t‖ ≤ M*C/T) := by
  obtain ⟨T₀,C,hT₀,hC,hbound⟩ := insertWord_compact_C1_bound hK r (B • (1:E →L[ℝ] E)) D amps amps' ha hc hd
  obtain ⟨d,hsel⟩ := exists_packet_selector n
  refine ⟨T₀,C,hT₀,hC,?_⟩
  intro T hT history α b M MH a hhistory hα hM hMH hnα hnHistory hhistPos hαpos hround
  dsimp only
  intro x hx
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
  obtain ⟨hq,he⟩ := hbound T hT x hx
  have hne (j : Fin n) (t : ℝ) : packetStretch (fun i => amps i x) T t j ≠ 0 := by
    have := (hq j t).1
    linarith
  let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
  let A' := fun x t => fderiv ℝ (fun y => A y t) x
  let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
  have hdiff (t : ℝ) : DifferentiableAt ℝ (fun y => A y t) x :=
    (insertWord_hasFDerivAt history α r (B • (1:E →L[ℝ] E)) D amps (fun j => amps' j x)
      (ha x hx) a T t (fun j => hne j _)).differentiableAt
  have hjet : ContDiff ℝ ∞ (A' x) :=
    insertWord_actual_jet_smooth history α hα r (B • (1:E →L[ℝ] E)) D amps (fun j => amps' j x)
      (ha x hx) a T hne
  have hphase (t : ℝ) := block_actual_fderiv_coeff b t (hdiff t)
  have hPeq (t : ℝ) : P' x t=phaseCoefficientInjection.comp (A' x t) := hphase t |>.fderiv
  refine ⟨insertWord_smooth history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T hhistory hα hne,
    hjet,block_actual_fderiv_smooth b hdiff hjet,fun t => (hdiff t).hasFDerivAt,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact (hphase t).differentiableAt.hasFDerivAt
  · intro t u w
    change P' x t u w = (0,A' x t u*w.1)
    rw [hPeq t]
    rfl
  · exact insertWord_nonneg history α r B D (fun j => amps j x) a T hTpos hhistPos hαpos hround
      (fun t v => nonlinearBergerWord_nonneg r B D (fun j => amps j x) T t (d (duration n*t))
        (fun j hj => (hsel _ j hj).1) (le_trans (by norm_num) (hq _ t).1) hD hBD v)
  · intro t
    calc
      ‖A x t‖ ≤ ‖A x t-history t‖+‖history t‖ := norm_le_norm_sub_add _ _
      _ ≤ M*C/T+MH := add_le_add (he history α M a hM hnα t).1 (hnHistory t)
      _ ≤ MH+M*C := by
        have hi : M*C/T ≤ M*C := (div_le_self (mul_nonneg hM hC) (hT₀.trans hT))
        linarith
  · intro t
    exact (he history α M a hM hnα t).2
  · intro t
    exact (block_actual_fderiv_norm b t (hdiff t)).trans (he history α M a hM hnα t).2

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set MeasureTheory
open scoped ContDiff BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_3
attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_3
lemma unitPacketJet_smooth (a' : Fin n → H →L[ℝ] ℝ) (X : Fin n → E) :
    ContDiff ℝ ∞ (unitPacketJet a' X) := by
  unfold unitPacketJet
  apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => duration n)).smul
  apply ContDiff.sum
  intro j _
  have he : (fun t => (a' j).smulRight (bump j (duration n*t) • X j))=
      (fun t => bump j (duration n*t) • (a' j).smulRight (X j)) := by
    ext t z
    simp only [ContinuousLinearMap.smulRight_apply,smul_apply]
    exact smul_comm _ _ _
  rw [he]
  exact ((bump_smooth j).comp (contDiff_const.mul contDiff_id)).smul contDiff_const

/-- A single value-and-operator-jet bound on a compact parameter set, chosen
before any physical history, duration or radial coefficients. -/
theorem compact_ideal_packet_bound {K : Set H} (hK : IsCompact K)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K)
    (X : Fin n → E) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x ∈ K,
      (∀ t,‖unitPacketCoefficient (fun j => amps j x) X t‖ ≤ C) ∧
      (∀ t,‖unitPacketJet (fun j => amps' j x) X t‖ ≤ C) ∧
      (∫ t in (0:ℝ)..1,‖unitPacketCoefficient (fun j => amps j x) X t‖)+
        (∫ t in (0:ℝ)..1,‖unitPacketJet (fun j => amps' j x) X t‖) ≤ 2*C := by
  classical
  obtain ⟨U,hU,hbound⟩ := compact_amplitude_jet_bound hK amps amps' hc hd
  choose B hB hb using fun j : Fin n => packet_functions_bounded j
  let C := duration n * ∑ j : Fin n,U*B j*‖X j‖
  have hC : 0 ≤ C := mul_nonneg (duration_pos n).le (Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg hU (hB j)) (norm_nonneg _)))
  refine ⟨C,hC,?_⟩
  intro x hx
  have hv (t : ℝ) : ‖unitPacketCoefficient (fun j => amps j x) X t‖ ≤ C := by
    rw [unitPacketCoefficient,norm_smul,Real.norm_eq_abs,abs_of_pos (duration_pos n)]
    apply mul_le_mul_of_nonneg_left _ (duration_pos n).le
    calc
      ‖packetCoefficient (fun j => amps j x) X (duration n*t)‖ ≤
          ∑ j : Fin n,‖(amps j x*bump j (duration n*t)) • X j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,U*B j*‖X j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound x hx j).1 (hb j _).1 (abs_nonneg _) hU) (norm_nonneg _)
  have hj (t : ℝ) : ‖unitPacketJet (fun j => amps' j x) X t‖ ≤ C := by
    rw [unitPacketJet,norm_smul,Real.norm_eq_abs,abs_of_pos (duration_pos n)]
    apply mul_le_mul_of_nonneg_left _ (duration_pos n).le
    calc
      _ ≤ ∑ j : Fin n,‖(amps' j x).smulRight (bump j (duration n*t) • X j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,U*B j*‖X j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_eq_abs,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound x hx j).2 (hb j _).1 (abs_nonneg _) hU) (norm_nonneg _)
  refine ⟨hv,hj,?_⟩
  have hvI := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((unitPacketCoefficient_smooth (fun j => amps j x) X).continuous.norm.intervalIntegrable 0 1)
    (intervalIntegrable_const (c := C)) (fun t _ => hv t)
  have hjI := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((unitPacketJet_smooth (fun j => amps' j x) X).continuous.norm.intervalIntegrable 0 1)
    (intervalIntegrable_const (c := C)) (fun t _ => hj t)
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hvI hjI
  linarith

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set

/-- Positive-time scalar baseline with a continuous global extension. This
avoids making a false global nonsingularity claim at negative time. -/
lemma clipped_scalarBaseline_continuous {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    Continuous (fun t => scalarBaseline A p θ (max 0 (t-a))) := by
  have hc : ContinuousOn (scalarBaseline A p θ) (Ici 0) := by
    intro t ht
    exact (actual_scalar_baseline_deriv hA hp hMA hMp hAn hpn hAp hθ ht).continuousAt.continuousWithinAt
  exact hc.comp_continuous (continuous_const.max (continuous_id.sub continuous_const))
    (fun t => show 0 ≤ max 0 (t-a) from le_max_left _ _)

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_22
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_22
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_20_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_20
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_20_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_20
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_5_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_5_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- From the actual nonlinear coefficient producer and physical estimates to
an actual normalized second-order transmission C1 estimate. Every error
constant and duration threshold is chosen before the incoming history. -/
theorem compact_inserted_endpoint_C1 (basis : OrthonormalBasis ι ℝ E)
    (hbasis : OrthonormalBasis κ ℝ H) {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ Z C J : ℝ,1 ≤ T₀ ∧ 0 ≤ Z ∧ 1 ≤ C ∧ 0 ≤ J ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ)
        (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let v := fun t => scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (max 0 (t-a))
      let W := fun x => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
        (unitPacketCoefficient (fun j => amps j x) (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t)) 1 1
      let Y := fun x => Real.exp (-(∫ t in a..a+T,v t)) •
        (operatorValue (A x) b l (a+T)*Ring.inverse (operatorValue (A x) b l a))
      let η := (3*C/γ+4*C^2/γ^2)*(δ+T⁻¹+ε)
      ∀ x ∈ S,max ‖Y x-W x‖ ‖fderiv ℝ Y x-fderiv ℝ W x‖ ≤ Real.exp (2*J+J*η)*(J*η) := by
  let X := fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)
  obtain ⟨MI,hMI,hideal⟩ := compact_ideal_packet_bound hK amps amps' hc hd X
  obtain ⟨J,hCJ,hJ,hendpoint⟩ := actual_physical_endpoint_C1 basis hbasis (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hMI)
  obtain ⟨T₁,Z,C,hT₁,hZ,hC,hphysical⟩ := compact_inserted_physical_estimates basis hK
    r B β p₀ θ γ M D hD hBD hM hB hθ hγ hden hroot amps amps' ha hc hd
  obtain ⟨T₂,JC,hT₂,hJC,hproduce⟩ := actual_insertWord_compact_producer hK r B D hD hBD amps amps' ha hc hd
  refine ⟨max T₁ T₂,Z,C,J,hT₁.trans (le_max_left _ _),hZ,hC,hJ,?_⟩
  intro T hT history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb hnα hαpos hnb
    hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb hsmall heps
  dsimp only
  intro x hx
  have hT₁T : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT₂T : T₂ ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₁.trans hT₁T)
  let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
  let A' := fun x t => fderiv ℝ (fun y => A y t) x
  let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
  let v := fun t => scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (max 0 (t-a))
  let I := fun x t => unitPacketCoefficient (fun j => amps j x) X t
  let I' := fun x t => unitPacketJet (fun j => amps' j x) X t
  have prod (q : H) (hq : q ∈ S) := hproduce T hT₂T history α b M MH a hhistory hα hM hMH hnα hnHistory
    hhPos (fun t _ => hαpos t) hround q (hSK hq)
  dsimp only at prod
  let MA := MH+M*JC
  let MB := 1+MA+Mb+M*JC
  have hMA : 0 ≤ MA := add_nonneg hMH (mul_nonneg hM hJC)
  have hMB : 0 ≤ MB := by dsimp [MB] <;> positivity
  have hnA (q : H) (hq : q ∈ S) (t : ℝ) : ‖A q t‖ ≤ MA := (prod q hq).2.2.2.2.2.2.2.1 t
  have hnP (q : H) (hq : q ∈ S) (t : ℝ) : ‖P' q t‖ ≤ MB := by
    calc
      _ ≤ M*JC/T := (prod q hq).2.2.2.2.2.2.2.2.2 t
      _ ≤ M*JC := div_le_self (mul_nonneg hM hJC) (hT₂.trans hT₂T)
      _ ≤ MB := by dsimp [MB] <;> linarith
  have hnBlock (q : H) (hq : q ∈ S) (t : ℝ) : ‖block (leftAction (A q)) b t‖ ≤ MB := by
    apply (block_bound hMA hMb (fun t => (leftAction_norm_le (A q) t).trans (hnA q hq t)) hnb t).trans
    dsimp [MB]
    linarith [mul_nonneg hM hJC]
  have hαshift : Continuous (fun s => α (a+s)*B) :=
    (hα.continuous.comp (continuous_const.add continuous_id)).mul_const B
  have hbshift : Continuous (fun s => b (a+s)) := hb.comp (continuous_const.add continuous_id)
  have hnαshift (t : ℝ) : |α (a+t)*B| ≤ M*B := by
    rw [abs_mul,abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hnα _) hB
  have hv : Continuous v := clipped_scalarBaseline_continuous hαshift hbshift (mul_nonneg hM hB) hMb
    hnαshift (fun t => hnb _) (fun t _ => mul_nonneg (hαpos _) hB) hθ a
  let η := (3*C/γ+4*C^2/γ^2)*(δ+T⁻¹+ε)
  have hC0 : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1).trans hC
  have hd0 : 0 ≤ δ+T⁻¹+ε := by positivity
  have hη : 0 ≤ η := by dsimp [η] <;> positivity
  have hvbound : 2*C*(δ+T⁻¹+ε)/γ ≤ η := by
    calc
      _ ≤ 2*C*(δ+T⁻¹+ε)/γ+(C/γ*(δ+T⁻¹+ε)+4*C^2/γ^2*(δ+T⁻¹+ε)) := by
        apply le_add_of_nonneg_right
        positivity
      _ = η := by dsimp [η] <;> ring
  have hjbound : C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2 ≤ η := by
    calc
      _ ≤ (C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2)+2*C/γ*(δ+T⁻¹+ε) := by
        apply le_add_of_nonneg_right
        positivity
      _ = η := by dsimp [η] <;> ring
  have hest (h : H) (hh : ‖h‖ ≤ 1) := hphysical T hT₁T history α b MH Mb l B₀ a δ ε
    hhistory hα hb hMH hMb hnα hαpos hnb hnHistory hhPos hround hl hcenter hbcenter ha₀
    hδ hε hαclose hbclose hγb hsmall heps x (hSK hx) h hh
  dsimp only at hest
  apply hendpoint A b v P' A' I I' S x MB MA Mb MI l a T η hS hSc hx
    (fun q hq => (prod q hq).1.continuous) hb hv
    (fun q hq => (prod q hq).2.2.1.continuous)
    (fun q hq => (prod q hq).2.2.2.2.2.1)
    (fun q hq => (prod q hq).2.2.2.2.1) hMB hMA hMb hMI hnBlock hnP hnA hnb
    (fun q hq => (prod q hq).2.2.2.2.2.2.1) hl ha₀ hTpos hη
  · intro q hq
    exact (unitPacketCoefficient_smooth (fun j => amps j q) X).continuous.continuousOn
  · intro q hq
    exact (unitPacketJet_smooth (fun j => amps' j q) X).continuous.continuousOn
  · intro q hq u hu
    exact unitPacketCoefficient_hasFDerivAt amps X (fun j => amps' j q) (ha q (hSK hq)) u
  · intro q hq u hu
    exact (hideal q (hSK hq)).1 u
  · intro q hq u hu
    exact (hideal q (hSK hq)).2.1 u
  · exact (hideal x (hSK hx)).2.2
  · calc
      _ = ∫ t in a..a+T,‖orthogonalMatrix basis (slope (A x) b l t)-
          orthogonalMatrix basis (scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (t-a) • (1:E →L[ℝ] E)+T⁻¹ • I x (T⁻¹*(t-a)))‖ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith : a ≤ a+T)] at ht
        dsimp only [v]
        rw [max_eq_right (by linarith [ht.1] : 0 ≤ t-a)]
      _ ≤ 2*C*(δ+T⁻¹+ε)/γ := (hest 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).2.1
      _ ≤ η := hvbound
  · intro i
    change (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b P' l x t (hbasis i))-
      orthogonalMatrix basis (T⁻¹ • unitPacketJet (fun j => amps' j x) X (T⁻¹*(t-a)) (hbasis i))‖) ≤ η
    simp only [unitPacketJet,unitPacketCoefficient_jet_apply]
    exact ((hest (hbasis i) (by simp)).2.2.2).trans hjbound

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} [NeZero n]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_23
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_23
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_21
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_21
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_21_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_21
/-- Actual parameter differentiability of every center-regular value and slope
for compactly supported smooth insertions. Bounds are local in parameter,
not artificially global in the unbounded control space. -/
theorem actual_insertWord_differentiable {K : Set H} (hK : IsCompact K)
    (r B : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ C : ℝ,1 ≤ T₀ ∧ 0 ≤ C ∧ ∀ T ≥ T₀,
    ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (M MH Mb a l B₀ : ℝ)
      (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ M → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,‖history t‖ ≤ MH) → (∀ t,|b t| ≤ Mb) →
      (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),0 ≤ α t) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 ≤ a → 0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
      ∀ x ∈ S,∀ t : ℝ,
      HasFDerivAt (fun y => operatorValue (A y) b l t) (valueJet A b P' l x t) x ∧
      HasFDerivAt (fun y => slope (A y) b l t) (slopeJet A b P' l x t) x ∧
      IsUnit (operatorValue (A x) b l t) := by
  obtain ⟨T₀,C,hT₀,hC,hproduce⟩ := actual_insertWord_compact_producer hK r B D hD hBD amps amps' ha hc hd
  refine ⟨T₀,C,hT₀,hC,?_⟩
  intro T hT history α b M MH Mb a l B₀ S hS hSc hSK hhistory hα hb hM hMH hMb hnα hnHistory hnb
    hhPos hαpos hround ha₀ hl hcenter hbcenter
  dsimp only
  let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
  let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
  have prod (q : H) (hq : q ∈ S) := hproduce T hT history α b M MH a hhistory hα hM hMH hnα hnHistory
    hhPos hαpos hround q (hSK hq)
  dsimp only at prod
  let MA := MH+M*C
  let MB := 1+MA+Mb+M*C
  have hMA : 0 ≤ MA := add_nonneg hMH (mul_nonneg hM hC)
  have hMB : 0 ≤ MB := by dsimp [MB] <;> positivity
  have hnA (q : H) (hq : q ∈ S) (t : ℝ) : ‖A q t‖ ≤ MA := (prod q hq).2.2.2.2.2.2.2.1 t
  have hnP (q : H) (hq : q ∈ S) (t : ℝ) : ‖P' q t‖ ≤ MB := by
    calc
      _ ≤ M*C/T := (prod q hq).2.2.2.2.2.2.2.2.2 t
      _ ≤ M*C := div_le_self (mul_nonneg hM hC) (hT₀.trans hT)
      _ ≤ MB := by dsimp [MB] <;> linarith
  have hnBlock (q : H) (hq : q ∈ S) (t : ℝ) : ‖block (leftAction (A q)) b t‖ ≤ MB := by
    apply (block_bound hMA hMb (fun t => (leftAction_norm_le (A q) t).trans (hnA q hq t)) hnb t).trans
    dsimp [MB]
    linarith [mul_nonneg hM hC]
  have hTA : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
  intro x hx t
  have hunit : IsUnit (operatorValue (A x) b l t) := by
    apply actual_value_unit_all_time (prod x hx).1.continuous hb hMA hMb (hnA x hx) hnb
      (prod x hx).2.2.2.2.2.2.1 hl ?_ hbcenter
    intro s hs v
    rw [insertWord_before _ _ _ _ _ _ _ _ _ hTA (hs.trans ha₀)]
    exact hcenter s hs v
  have hf := flow_hasFDerivAt_parameter_on (fun q => block (leftAction (A q)) b) P'
    hS hSc (fun q hq => block_continuous (leftAction_continuous (prod q hq).1.continuous) hb)
    (fun q hq => (prod q hq).2.2.1.continuous) (fun q hq => (prod q hq).2.2.2.2.1)
    hMB hnBlock hnP ((1:E →L[ℝ] E),l • (1:E →L[ℝ] E)) hx t
  refine ⟨(ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp x hf,?_,hunit⟩
  exact slope_hasFDerivAt_jet_on A b P' hS hSc (fun q hq => (prod q hq).1.continuous) hb
    (fun q hq => (prod q hq).2.2.1.continuous) (fun q hq => (prod q hq).2.2.2.2.1)
    hMB hnBlock hnP l hx t hunit

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_24
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_24
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_22_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_22_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_22_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_22_r46a521_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_6_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_6_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_7
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_7_r46a521_1 : NormedSpace ℝ (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
theorem compact_inserted_outgoing_C1 (basis : OrthonormalBasis ι ℝ E)
    {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ Z C : ℝ,1 ≤ T₀ ∧ 0 ≤ Z ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ)
        (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let Q := fun x => orthogonalMatrix basis (slope (A x) b l (a+T))-θ • (1:Matrix ι ι ℝ)
      ∀ x ∈ S,DifferentiableAt ℝ Q x ∧ max ‖Q x‖ ‖fderiv ℝ Q x‖ ≤ C*(δ+T⁻¹+ε) := by
  obtain ⟨T₁,Z,C,hT₁,hZ,hC,hphysical⟩ := compact_inserted_physical_estimates basis hK
    r B β p₀ θ γ M D hD hBD hM hB hθ hγ hden hroot amps amps' ha hc hd
  obtain ⟨T₂,JC,hT₂,hJC,hproduce⟩ := actual_insertWord_differentiable hK r B D hD hBD amps amps' ha hc hd
  let V := C+C/γ
  let R := (C+2*C*(C+C/γ))/γ
  let L := ((|B|+|θ|)/γ)*‖(1:Matrix ι ι ℝ)‖
  have hC0 : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1).trans hC
  have hV : 0 ≤ V := by dsimp [V] <;> positivity
  have hR : 0 ≤ R := by dsimp [R] <;> positivity
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  refine ⟨max T₁ T₂,Z,1+V+R+L,hT₁.trans (le_max_left _ _),hZ,by linarith,?_⟩
  intro T hT history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb hnα hαpos hnb
    hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb hsmall heps
  dsimp only
  intro x hx
  have hT₁T : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT₂T : T₂ ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₁.trans hT₁T)
  have hTne : T ≠ 0 := ne_of_gt hTpos
  let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
  let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
  let Q := fun x => orthogonalMatrix basis (slope (A x) b l (a+T))-θ • (1:Matrix ι ι ℝ)
  let d := δ+T⁻¹+ε
  have hd0 : 0 ≤ d := by dsimp [d] <;> positivity
  have hslope := (hproduce T hT₂T history α b M MH Mb a l B₀ S hS hSc hSK hhistory hα hb hM hMH hMb
    hnα hnHistory hnb hhPos (fun t _ => hαpos t) hround ha₀ hl hcenter hbcenter x hx (a+T)).2.1
  have hQ : HasFDerivAt Q ((orthogonalMatrix basis).comp (slopeJet A b P' l x (a+T))) x :=
    ((orthogonalMatrix basis).hasFDerivAt.comp x hslope).sub_const _
  have hest (h : H) (hh : ‖h‖ ≤ 1) := hphysical T hT₁T history α b MH Mb l B₀ a δ ε
    hhistory hα hb hMH hMb hnα hαpos hnb hnHistory hhPos hround hl hcenter hbcenter ha₀
    hδ hε hαclose hbclose hγb hsmall heps x (hSK hx) h hh
  dsimp only at hest
  have hend : a+T ∈ Icc a (a+T) := ⟨by linarith,le_rfl⟩
  have harg : T⁻¹*(a+T-a)=1 := by rw [add_sub_cancel_left,inv_mul_cancel₀ hTne]
  let v := scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ T
  have hbase : |v-θ| ≤ ((|B|+|θ|)/γ)*δ := by
    apply berger_scalar_baseline_close (hα.continuous.comp (continuous_const.add continuous_id))
      (hb.comp (continuous_const.add continuous_id)) hM hMb hθ hγ hδ
      (fun t => hnα _) (fun t => hnb _) (fun t _ => mul_nonneg (hαpos _) hB) hroot
      (fun t ht => hαclose (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (fun t ht => hbclose (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (fun t ht => hγb (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩) T ⟨hTpos.le,le_rfl⟩
  have hval : ‖Q x‖ ≤ (V+L)*d := by
    have he := (hest 0 (by simp)).1 (a+T) hend
    simp only [add_sub_cancel_left,inv_mul_cancel₀ hTne,unitPacketCoefficient_end,smul_zero,add_zero] at he
    have he' : ‖orthogonalMatrix basis (slope (A x) b l (a+T))-v • (1:Matrix ι ι ℝ)‖ ≤ V*d := by
      simpa only [map_smul,orthogonalMatrix_one] using he
    have hb' : ‖v • (1:Matrix ι ι ℝ)-θ • (1:Matrix ι ι ℝ)‖ ≤ L*δ := by
      rw [← sub_smul,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hbase (norm_nonneg _)).trans_eq (by dsimp [L] <;> ring)
    calc
      _ ≤ ‖orthogonalMatrix basis (slope (A x) b l (a+T))-v • (1:Matrix ι ι ℝ)‖+
        ‖v • (1:Matrix ι ι ℝ)-θ • (1:Matrix ι ι ℝ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ V*d+L*δ := add_le_add he' hb'
      _ ≤ (V+L)*d := by
        have : δ ≤ d := by dsimp [d] <;> linarith [inv_nonneg.mpr hTpos.le]
        nlinarith [mul_le_mul_of_nonneg_left this hL]
  have hjet : ‖fderiv ℝ Q x‖ ≤ R*d := by
    rw [hQ.fderiv]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hR hd0)
    intro h hh
    have he := (hest h hh.le).2.2.1 (a+T) hend
    simp only [add_sub_cancel_left,inv_mul_cancel₀ hTne,unitPacketCoefficient_end,smul_zero,map_zero,sub_zero] at he
    change ‖orthogonalMatrix basis (slopeJet A b P' l x (a+T) h)‖ ≤ _
    apply he.trans
    calc
      (C+2*C*(C+C/γ))*(δ+T⁻¹+ε)/(γ*T) = R*d/T := by dsimp [R,d] <;> ring
      _ ≤ R*d := div_le_self (mul_nonneg hR hd0) (hT₁.trans hT₁T)
  refine ⟨hQ.differentiableAt,max_le ?_ ?_⟩
  · exact hval.trans (mul_le_mul_of_nonneg_right (by linarith : V+L ≤ 1+V+R+L) hd0)
  · exact hjet.trans (mul_le_mul_of_nonneg_right (by linarith : R ≤ 1+V+R+L) hd0)

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_25
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_25
lemma normalized_transmission_differentiableAt (A : H → ℝ → E →L[ℝ] E)
    (b : ℝ → ℝ) (l a t c : ℝ) {x : H}
    {Da Dt : H →L[ℝ] E →L[ℝ] E}
    (ha : HasFDerivAt (fun y => operatorValue (A y) b l a) Da x)
    (ht : HasFDerivAt (fun y => operatorValue (A y) b l t) Dt x)
    (hu : IsUnit (operatorValue (A x) b l a)) :
    DifferentiableAt ℝ (fun y => c • (operatorValue (A y) b l t*
      Ring.inverse (operatorValue (A y) b l a))) x :=
  (ht.mul' (clm_inverse_fderiv hu ha)).differentiableAt.const_smul c
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma small_radius_bounds {G L F θ d : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hF : 0 ≤ F) (hθ : 0 < θ) (hd : 0 ≤ d)
    (h : d ≤ min (1/(1+G)) (θ/(2*(1+L+F)))) :
    G*d ≤ 1 ∧ (L+F)*d ≤ θ/2 := by
  constructor
  · have hi := (le_div_iff₀ (show 0 < 1+G by linarith)).1 (h.trans (min_le_left _ _))
    nlinarith
  · have hratio : (L+F)/(2*(1+L+F)) ≤ 1/2 :=
      (div_le_iff₀ (show 0 < 2*(1+L+F) by positivity)).2 (by linarith)
    calc
      (L+F)*d ≤ (L+F)*(θ/(2*(1+L+F))) :=
        mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _)) (add_nonneg hL hF)
      _ = ((L+F)/(2*(1+L+F)))*θ := by ring
      _ ≤ (1/2)*θ := mul_le_mul_of_nonneg_right hratio hθ.le
      _ = θ/2 := by ring

lemma source_small_of_total {n : ℕ} (f : Fin n → ℝ) (hf : ∀ j,0 ≤ f j)
    {Z L δ u d θ F : ℝ} (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hfF : (∑ j,f j*Z) ≤ F)
    (hδ : δ ≤ d) (hu : u ≤ d) (hd : 0 ≤ d) (hS : (L+F)*d ≤ θ/2) :
    L*δ+u*(∑ j,f j*Z) ≤ θ/2 := by
  have hz : 0 ≤ ∑ j,f j*Z := Finset.sum_nonneg (fun j _ => mul_nonneg (hf j) hZ)
  calc
    _ ≤ L*d+d*F := add_le_add (mul_le_mul_of_nonneg_left hδ hL) (mul_le_mul hu hfF hz hd)
    _ = (L+F)*d := by ring
    _ ≤ θ/2 := hS

lemma exponential_error_linear {J G d : ℝ} (hJ : 0 ≤ J) (hG : 0 ≤ G)
    (hd : 0 ≤ d) (hGd : G*d ≤ 1) :
    Real.exp (2*J+J*(G*d))*(J*(G*d)) ≤ (Real.exp (3*J)*J*G)*d := by
  calc
    _ ≤ Real.exp (3*J)*(J*(G*d)) := by
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hGd hJ]
    _ = _ := by ring

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_26
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_26
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_23_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_23_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_23_r46a521_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_23_r46a521_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_8
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_8_r46a521_1 : NormedSpace ℝ (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_9_r46a521_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_9_r46a521_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
theorem compact_inserted_linear_C1_oai (basis : OrthonormalBasis ι ℝ E)
    (hbasis : OrthonormalBasis κ ℝ H) {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 < θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ ρ C : ℝ,1 ≤ T₀ ∧ 0 < ρ ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ)
        (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      δ+T⁻¹+ε ≤ ρ →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let v := fun t => scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (max 0 (t-a))
      let W := fun x => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
        (unitPacketCoefficient (fun j => amps j x) (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t)) 1 1
      let Y := fun x => Real.exp (-(∫ t in a..a+T,v t)) •
        (operatorValue (A x) b l (a+T)*Ring.inverse (operatorValue (A x) b l a))
      let Q := fun x => orthogonalMatrix basis (slope (A x) b l (a+T))-θ • (1:Matrix ι ι ℝ)
      ∀ x ∈ S,DifferentiableAt ℝ Y x ∧ DifferentiableAt ℝ Q x ∧
        max (max ‖Y x-W x‖ ‖fderiv ℝ Y x-fderiv ℝ W x‖)
          (max ‖Q x‖ ‖fderiv ℝ Q x‖) ≤ C*(δ+T⁻¹+ε) := by
  obtain ⟨T₁,Z₁,C₁,J,hT₁,hZ₁,hC₁,hJ,hend⟩ := compact_inserted_endpoint_C1 basis hbasis hK
    r B β p₀ θ γ M D hD hBD hM hB hθ.le hγ hden hroot amps amps' ha hc hd
  obtain ⟨T₂,Z₂,C₂,hT₂,hZ₂,hC₂,hout⟩ := compact_inserted_outgoing_C1 basis hK
    r B β p₀ θ γ M D hD hBD hM hB hθ.le hγ hden hroot amps amps' ha hc hd
  obtain ⟨T₃,JC,hT₃,hJC,hdiff⟩ := actual_insertWord_differentiable hK r B D hD hBD amps amps' ha hc hd
  let G := 3*C₁/γ+4*C₁^2/γ^2
  let L := (|B|+|θ|)/γ
  let F := ∑ j : Fin n,|β/(p₀+2*θ)| *(Z₁+Z₂)*‖r • (B • (1:E →L[ℝ] E))+D j‖
  have hC₁0 : 0 ≤ C₁ := (by norm_num : (0:ℝ) ≤ 1).trans hC₁
  have hC₂0 : 0 ≤ C₂ := (by norm_num : (0:ℝ) ≤ 1).trans hC₂
  have hG : 0 ≤ G := by dsimp [G] <;> positivity
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hF : 0 ≤ F := by dsimp [F] <;> positivity
  let ρ := min (1/(1+G)) (θ/(2*(1+L+F)))
  let CE := Real.exp (3*J)*J*G
  have hCE : 0 ≤ CE := by dsimp [CE] <;> positivity
  refine ⟨max T₁ (max T₂ T₃),ρ,1+CE+C₂,hT₁.trans (le_max_left _ _),by dsimp [ρ] <;> positivity,by linarith,?_⟩
  intro T hT history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb hnα hαpos hnb
    hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb hsmall heps
  dsimp only
  intro x hx
  have hT₁T : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT₂T : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT₃T : T₃ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₁.trans hT₁T)
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.mpr hTpos.le
  let d := δ+T⁻¹+ε
  have hd0 : 0 ≤ d := by dsimp [d] <;> positivity
  have hδd : δ ≤ d := by dsimp [d] <;> linarith
  have hTid : T⁻¹ ≤ d := by dsimp [d] <;> linarith
  obtain ⟨hGd,hSd⟩ := small_radius_bounds hG hL hF hθ hd0 hsmall
  have hs (Z : ℝ) (hZ : 0 ≤ Z) (hZZ : Z ≤ Z₁+Z₂) :
      L*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 := by
    have hzF : (∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ F := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZZ (abs_nonneg _)) (norm_nonneg _)
    have hh := source_small_of_total (fun j : Fin n => |β/(p₀+2*θ)| *‖r • (B • (1:E →L[ℝ] E))+D j‖)
      (fun j => mul_nonneg (abs_nonneg _) (norm_nonneg _)) hZ hL
      (by simpa only [mul_right_comm] using hzF) hδd hTid hd0 hSd
    simpa only [mul_right_comm] using hh
  have he := hend T hT₁T history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb
    hnα hαpos hnb hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb
    (hs Z₁ hZ₁ (by linarith)) heps x hx
  have ho := hout T hT₂T history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb
    hnα hαpos hnb hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb
    (hs Z₂ hZ₂ (by linarith)) heps x hx
  have hf := hdiff T hT₃T history α b M MH Mb a l B₀ S hS hSc hSK hhistory hα hb hM hMH hMb
    hnα hnHistory hnb hhPos (fun t _ => hαpos t) hround ha₀ hl hcenter hbcenter x hx
  dsimp only at he ho hf
  refine ⟨normalized_transmission_differentiableAt _ _ _ _ _ _ (hf a).1 (hf (a+T)).1 (hf a).2.2,ho.1,max_le ?_ ?_⟩
  · apply he.trans
    exact (exponential_error_linear hJ hG hd0 hGd).trans
      (mul_le_mul_of_nonneg_right (by linarith : CE ≤ 1+CE+C₂) hd0)
  · exact ho.2.trans (mul_le_mul_of_nonneg_right (by linarith : C₂ ≤ 1+CE+C₂) hd0)

end HarmonicCounterexample.LinearODE

end

end OAI
end

theorem solution.{u_1, u_2, u_3, u_4} : type_of% @OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1_oai.{u_1, u_2, u_3, u_4} := @OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1_oai.{u_1, u_2, u_3, u_4}
