-- Prove2me | Definitions.hex_c7.hex_37.Def_Chemotaxis_Paper2_IntervalMildPicard
-- name    : Chemotaxis_Paper2_IntervalMildPicard
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:41:54.502158+00:00
-- url     : https://prove2.me/theorems/c737e30b-361c-5f5b-aab3-00854048983d
-- title:
--   Picard iteration and conditional convergence for the Neumann chemotaxis mild equation
-- statement:
--   Let $I=[0,1]$ carry the first-countable topology inherited from $\mathbb R$, and let $f\colon I\to\mathbb R$ be the initial profile. The model parameters comprise a positive integer $N$, positive real numbers $\alpha,\gamma,m,\mu,\nu$, nonnegative real numbers $a,b,\beta$, and an unrestricted real coefficient $\chi_0$. A trajectory $v\colon\mathbb R\times I\to\mathbb R$ has continuous spatial slices up to $T$ if $v(t,\cdot)$ is continuous on all of $I$ for every $0<t\le T$. Joint measurability means that the map on $\mathbb R^2$ obtained by extending each spatial slice by zero outside $I$ is measurable.
--
--   Let $S(t)$ be the heat propagator given by the full periodized Neumann kernel integrated over $I$, with zero-extended spatial inputs. Write $Q$ for the chemotactic flux and $L$ for the logistic reaction, also extended by zero as spatial inputs. The divergence-form Duhamel map is defined by
--   $$
--   \Phi_f(v)(t,x)=S(t)f(x)-\chi_0\int_0^t\partial_x\bigl[S(t-s)Q(v(s,\cdot))\bigr](x)\,ds+\int_0^t\bigl[S(t-s)L(v(s,\cdot))\bigr](x)\,ds.
--   $$
--   The spatial derivative acts on the propagated flux rather than on the flux itself. The Picard sequence starts at $v_0(t,x)=S(t)f(x)$ and is defined by $v_{n+1}=\Phi_f(v_n)$ for every $n\in\mathbb N$. Its limit trajectory $v_*$ takes the pointwise limit wherever it exists on $(0,T]\times I$ and is set to zero for times outside $(0,T]$.
--
--   The scalar auxiliary facts state that a real sequence $(a_n)$ with $|a_{n+1}-a_n|\le K^nC_0$ for every $n\in\mathbb N$, where $0\le K<1$ and $C_0\ge0$, is Cauchy, and that every real Cauchy sequence has a real limit. The geometric tail $K^nC_0/(1-K)$ tends to zero for $0\le K<1$ and any real $C_0$. For the Picard sequence, assume $0\le K<1$, $C_0\ge0$, and
--   $$
--   |v_{n+1}(t,x)-v_n(t,x)|\le K^nC_0\quad\text{for every }n\in\mathbb N,\ 0<t\le T,\ x\in I.
--   $$
--   Then a real pointwise limit exists for each $0<t\le T$ and each $x\in I$, with
--   $$
--   |v_n(t,x)-v_*(t,x)|\le\frac{K^nC_0}{1-K}\quad\text{for every }0<t\le T,\ x\in I,\ n\in\mathbb N.
--   $$
--   If $T>0$, then for every $\varepsilon>0$ there exists $n_0\in\mathbb N$ such that for every $n\ge n_0$, every $0<t\le T$, and every $x\in I$, the error is strictly less than $\varepsilon$. If every iterate satisfies $|v_n(t,x)|\le M$ throughout this slab, then the limit satisfies the same bound there. Separately, if every iterate is nonnegative throughout the slab, then so is the limit. When $T>0$ and every iterate has continuous spatial slices up to $T$, the limit has continuous spatial slices up to $T$ as well.
--
--   For any two real-valued trajectories $v,w$ on $\mathbb R\times I$ and any $d\in\mathbb R$, the comparison hypothesis requires that if both trajectories have absolute value at most $M$ and are nonnegative throughout $(0,T]\times I$, have continuous spatial slices up to $T$, are jointly measurable after spatial zero extension, and satisfy $|v(t,x)-w(t,x)|\le d$ for every $0<t\le T$ and $x\in I$, then
--   $$
--   |\Phi_f(v)(t,x)-\Phi_f(w)(t,x)|\le Kd\quad\text{for every }0<t\le T,\ x\in I.
--   $$
--   With this hypothesis, $K\ge0$, $C_0\ge0$, and every iterate satisfying the stated bounds and regularity conditions, the initial estimate $|v_1(t,x)-v_0(t,x)|\le C_0$ throughout the slab yields the geometric increment estimate for all $n\in\mathbb N$. This implication does not require $K<1$. If $T>0$, $M>0$, $0\le K<1$, and $C_0\ge0$, then the geometric increment estimate and the same comparison hypothesis give $v_*(t,x)=\Phi_f(v_*)(t,x)$ for every $0<t\le T$ and $x\in I$, provided all iterates satisfy the stated bounds and regularity conditions and the limit itself has continuous spatial slices up to $T$ and is jointly measurable after spatial zero extension.
--
--   The solution data consist of $T>0$, $M>0$, and a trajectory satisfying the Duhamel equation, the bound $|v(t,x)|\le M$, nonnegativity $0\le v(t,x)$, and strict positivity $0<v(t,x)$ for every $0<t\le T$ and $x\in I$, together with continuous spatial slices up to $T$ and joint measurability after spatial zero extension.
--
--   The mathematical role is to separate the quantitative convergence of the Picard sequence from the identification of its limit as a mild solution. The geometric estimate controls the error uniformly on the positive-time slab, while the comparison hypothesis and the stated admissibility conditions identify the limit with its Duhamel image. Strict positivity is a separate requirement of the solution data, not a conclusion of convergence.
-- source:
--   Chemotaxis/Paper2/IntervalMildPicard.lean, lines 46-396, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a8.hex_9c.Def_Chemotaxis_Paper2_IntervalDuhamelIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalGradientDuhamelMap
noncomputable section
namespace Chemotaxis.IntervalMildPicard
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
instance : FirstCountableTopology intervalDomainPoint :=
  inferInstanceAs (FirstCountableTopology (Set.Icc (0 : ℝ) 1))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A trajectory has continuous spatial slices if each time-slice is continuous. -/
def HasContinuousSlices (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → Continuous (u t)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A trajectory is jointly measurable: (s, x) ↦ u(s)(x) is measurable as a map ℝ × ℝ → ℝ
    (where the spatial argument is the underlying real of the subtype). -/
def HasJointMeasurability (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ => intervalDomainLift (u p.1) p.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The Picard iteration: u₀(t,x) = S(t)u₀(x), u_{n+1} = Φ(u₀, u_n). -/
def picardIter (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    : ℕ → (ℝ → intervalDomainPoint → ℝ)
  | 0 => fun t x => intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
  | n + 1 => fun t x => intervalGradientDuhamelMap p u₀ (picardIter p u₀ n) t x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- If a sequence of reals satisfies |a_{n+1} − a_n| ≤ K^n · C₀ with K < 1,
then the sequence is Cauchy, hence converges. -/
theorem real_cauchySeq_of_geometric_bound {a : ℕ → ℝ} {K C₀ : ℝ}
    (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ n : ℕ, |a (n + 1) - a n| ≤ K ^ n * C₀) :
    CauchySeq a := by
  have _ := hC₀
  refine cauchySeq_of_dist_le_of_summable (fun n => K ^ n * C₀) ?_ ?_
  · intro n
    rw [Real.dist_eq, abs_sub_comm]
    exact hbound n
  · exact Summable.mul_right C₀ (summable_geometric_of_lt_one hK_nn hK)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A Cauchy sequence in ℝ has a limit. -/
theorem real_cauchySeq_convergent {a : ℕ → ℝ} (h : CauchySeq a) :
    ∃ L : ℝ, Tendsto a atTop (nhds L) :=
  let ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h
  ⟨L, hL⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The pointwise limit of the Picard iterates exists at each (t,x). -/
theorem picardIter_pointwise_convergent (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ : ℝ} (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀) :
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      ∃ L : ℝ, Tendsto (fun n => picardIter p u₀ n t x) atTop (nhds L) := by
  intro t ht htT x
  exact real_cauchySeq_convergent
    (real_cauchySeq_of_geometric_bound hK hK_nn hC₀ (fun n => hbound n t ht htT x))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The pointwise limit function. -/
def picardLimit (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ)
    (t : ℝ) (x : intervalDomainPoint) : ℝ :=
  if 0 < t ∧ t ≤ T
  then atTop.limUnder (fun n => picardIter p u₀ n t x)
  else 0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The geometric tail sum K^n · C₀ / (1 − K) tends to 0. -/
 theorem geometric_tail_tendsto_zero {K C₀ : ℝ}
    (hK : K < 1) (hK_nn : 0 ≤ K) :
    Tendsto (fun n => K ^ n * C₀ / (1 - K)) atTop (nhds 0) := by
  have h1K : (0 : ℝ) < 1 - K := by linarith
  rw [show (0:ℝ) = 0 / (1 - K) from by simp]
  apply Tendsto.div_const
  have := tendsto_pow_atTop_nhds_zero_of_lt_one hK_nn hK |>.mul_const C₀
  simpa only [zero_mul] using this
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At each (t,x), the Cauchy sequence u_n(t,x) satisfies the tail bound
|u_n(t,x) - L| ≤ K^n · C₀ / (1 - K). This is the quantitative rate from
the geometric Cauchy bound. -/
theorem picardIter_pointwise_tail_bound (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ : ℝ} (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀)
    (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) (n : ℕ) :
    |picardIter p u₀ n t x - picardLimit p u₀ T t x| ≤ K ^ n * C₀ / (1 - K) := by
  have _ := hC₀
  set a := fun m => picardIter p u₀ m t x
  set d := fun m => K ^ m * C₀
  have hdist : ∀ m, dist (a m) (a m.succ) ≤ d m := by
    intro m; rw [Real.dist_eq, abs_sub_comm]; exact hbound m t ht htT x
  have hd_sum : Summable d :=
    Summable.mul_right C₀ (summable_geometric_of_lt_one hK_nn hK)
  have hcauchy : CauchySeq a := cauchySeq_of_dist_le_of_summable d hdist hd_sum
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_eq : picardLimit p u₀ T t x = L := by
    unfold picardLimit; simp only [ht, htT, and_self, ite_true]
    exact hL.limUnder_eq
  rw [hlim_eq, ← Real.dist_eq]
  calc dist (a n) L ≤ ∑' m, d (n + m) :=
        dist_le_tsum_of_dist_le_of_tendsto d hdist hd_sum hL n
    _ = K ^ n * C₀ / (1 - K) := by
        simp_rw [d, pow_add, mul_assoc]
        rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hK_nn hK]; ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem picardIter_uniform_convergence (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ : ℝ} (_hT : 0 < T) (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ n t x - picardLimit p u₀ T t x| < ε := by
  intro ε hε
  have htend := geometric_tail_tendsto_zero hK hK_nn (C₀ := C₀)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  exact ⟨N, fun n hn t ht htT x => by
    calc |picardIter p u₀ n t x - picardLimit p u₀ T t x|
        ≤ K ^ n * C₀ / (1 - K) :=
          picardIter_pointwise_tail_bound p u₀ hK hK_nn hC₀ hbound t ht htT x n
      _ < ε := by
          have h1K : (0 : ℝ) < 1 - K := by linarith
          have hnn : 0 ≤ K ^ n * C₀ / (1 - K) :=
            div_nonneg (mul_nonneg (pow_nonneg hK_nn n) hC₀) h1K.le
          have := hN n hn
          rwa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn] at this⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The limit trajectory is bounded: |u(t,x)| ≤ M when all iterates are. -/
theorem picardLimit_bounded (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ M : ℝ} (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀)
    (hball : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ n t x| ≤ M) :
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardLimit p u₀ T t x| ≤ M := by
  intro t ht htT x
  unfold picardLimit
  simp only [ht, htT, and_self, ite_true]
  set a := fun m => picardIter p u₀ m t x
  have hcauchy : CauchySeq a :=
    real_cauchySeq_of_geometric_bound hK hK_nn hC₀ (fun n => hbound n t ht htT x)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [hL.limUnder_eq]
  exact le_of_tendsto (hL.abs) (Eventually.of_forall (fun n => hball n t ht htT x))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The limit trajectory is nonneg: 0 ≤ u(t,x) when all iterates are nonneg. -/
theorem picardLimit_nonneg (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ : ℝ} (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀)
    (hnn : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      0 ≤ picardIter p u₀ n t x) :
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      0 ≤ picardLimit p u₀ T t x := by
  intro t ht htT x
  unfold picardLimit
  simp only [ht, htT, and_self, ite_true]
  set a := fun m => picardIter p u₀ m t x
  have hcauchy : CauchySeq a :=
    real_cauchySeq_of_geometric_bound hK hK_nn hC₀ (fun n => hbound n t ht htT x)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [hL.limUnder_eq]
  exact ge_of_tendsto hL (Eventually.of_forall (fun n => hnn n t ht htT x))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The Picard limit has continuous slices when all iterates do and the
convergence is uniform (which follows from the geometric bound). -/
theorem picardLimit_hasContinuousSlices (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ : ℝ} (hT : 0 < T) (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀)
    (hcont_iterates : ∀ n, HasContinuousSlices T (picardIter p u₀ n)) :
    HasContinuousSlices T (picardLimit p u₀ T) := by
  intro t ht htT
  -- Each u_n(t, ·) is continuous and u_n(t, ·) → u(t, ·) uniformly.
  -- By the uniform limit theorem, u(t, ·) is continuous.
  have hunif : TendstoUniformly (fun n => picardIter p u₀ n t) (picardLimit p u₀ T t) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hconv := picardIter_uniform_convergence p u₀ hT hK hK_nn hC₀ hbound ε hε
    obtain ⟨N, hN⟩ := hconv
    apply Filter.eventually_atTop.mpr
    exact ⟨N, fun n hn x => by
      rw [Real.dist_eq, abs_sub_comm]
      exact hN n hn t ht htT x⟩
  exact hunif.continuous (Eventually.of_forall (fun n => hcont_iterates n t ht htT) |>.frequently)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem picardLimit_is_mildSolution (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    {T K C₀ M : ℝ} (hT : 0 < T) (hK : K < 1) (hK_nn : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (_hM : 0 < M)
    (hbound : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀)
    (hball : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ n t x| ≤ M)
    (hball_nn : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      0 ≤ picardIter p u₀ n t x)
    (hcont_iterates : ∀ n, HasContinuousSlices T (picardIter p u₀ n))
    (hcont_limit : HasContinuousSlices T (picardLimit p u₀ T))
    (hmeas_iterates : ∀ n, HasJointMeasurability (picardIter p u₀ n))
    (hmeas_limit : HasJointMeasurability (picardLimit p u₀ T))
    (hcontract : ∀ (u w : ℝ → intervalDomainPoint → ℝ) (d : ℝ),
      (∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M) →
      (∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ u t x) →
      (∀ t, 0 < t → t ≤ T → ∀ x, |w t x| ≤ M) →
      (∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ w t x) →
      HasContinuousSlices T u →
      HasContinuousSlices T w →
      HasJointMeasurability u →
      HasJointMeasurability w →
      (∀ t, 0 < t → t ≤ T → ∀ x, |u t x - w t x| ≤ d) →
      ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
        |intervalGradientDuhamelMap p u₀ u t x
          - intervalGradientDuhamelMap p u₀ w t x| ≤ K * d) :
    IntervalMildSolution p T u₀ (picardLimit p u₀ T) := by
  have _ := hT
  intro t ht htT x
  unfold picardLimit
  simp only [ht, htT, and_self, ite_true]
  set a := fun m => picardIter p u₀ m t x
  set u := picardLimit p u₀ T
  have hcauchy : CauchySeq a :=
    real_cauchySeq_of_geometric_bound hK hK_nn hC₀ (fun n => hbound n t ht htT x)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  change atTop.limUnder a = _
  rw [hL.limUnder_eq]
  -- Goal: L = intervalGradientDuhamelMap p u₀ u t x
  -- Strategy: |Φ(u₀,u) - L| ≤ K * tail_n + tail_{n+1} → 0
  have h1K : (0:ℝ) < 1 - K := by linarith
  set tail := fun n => K ^ n * C₀ / (1 - K)
  -- u is bounded
  have hu_ball : ∀ s, 0 < s → s ≤ T → ∀ y, |u s y| ≤ M :=
    picardLimit_bounded p u₀ hK hK_nn hC₀ hbound hball
  -- u is nonneg
  have hu_nn : ∀ s, 0 < s → s ≤ T → ∀ y, 0 ≤ u s y :=
    picardLimit_nonneg p u₀ hK hK_nn hC₀ hbound hball_nn
  -- u_n - u tail bound
  have htail : ∀ n s, 0 < s → s ≤ T → ∀ y : intervalDomainPoint,
      |picardIter p u₀ n s y - u s y| ≤ tail n :=
    fun n s hs hsT y => picardIter_pointwise_tail_bound p u₀ hK hK_nn hC₀ hbound s hs hsT y n
  -- For every n: |Φu - L| ≤ |Φu - Φu_n| + |u_{n+1} - L| ≤ K·tail_n + tail_{n+1}
  have hkey : ∀ n, |intervalGradientDuhamelMap p u₀ u t x - L| ≤ K * tail n + tail (n + 1) := by
    intro n
    have htri := abs_sub_abs_le_abs_sub
        (intervalGradientDuhamelMap p u₀ u t x)
        (intervalGradientDuhamelMap p u₀ (picardIter p u₀ n) t x)
    calc |intervalGradientDuhamelMap p u₀ u t x - L|
        ≤ |intervalGradientDuhamelMap p u₀ u t x
            - intervalGradientDuhamelMap p u₀ (picardIter p u₀ n) t x|
          + |intervalGradientDuhamelMap p u₀ (picardIter p u₀ n) t x - L| :=
        abs_sub_le _ _ _
      _ = |intervalGradientDuhamelMap p u₀ u t x
            - intervalGradientDuhamelMap p u₀ (picardIter p u₀ n) t x|
          + |picardIter p u₀ (n+1) t x - L| := by rfl
      _ ≤ K * tail n + tail (n + 1) := by
          gcongr
          · exact hcontract u (picardIter p u₀ n) (tail n) hu_ball hu_nn
              (fun s hs hsT y => hball n s hs hsT y)
              (fun s hs hsT y => hball_nn n s hs hsT y)
              hcont_limit
              (hcont_iterates n)
              hmeas_limit
              (hmeas_iterates n)
              (fun s hs hsT y => by
                rw [abs_sub_comm]
                exact htail n s hs hsT y)
              t ht htT x
          · have hconv : L = picardLimit p u₀ T t x := by
              unfold picardLimit
              simp only [ht, htT, and_self, ite_true]
              exact hL.limUnder_eq.symm
            rw [hconv]
            exact picardIter_pointwise_tail_bound p u₀ hK hK_nn hC₀ hbound t ht htT x (n+1)
  -- K·tail_n + tail_{n+1} → 0 as n → ∞
  have hvanish : Tendsto (fun n => K * tail n + tail (n + 1)) atTop (nhds 0) := by
    have := geometric_tail_tendsto_zero hK hK_nn (C₀ := C₀)
    have h2 := this.comp (tendsto_add_atTop_nat 1)
    simpa [add_comm] using this.const_mul K |>.add h2
  -- |Φu - L| ≤ 0, hence = 0
  have habs_le_zero : |intervalGradientDuhamelMap p u₀ u t x - L| ≤ 0 :=
    le_of_forall_pos_le_add (fun ε hε => by
      rw [zero_add]
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hvanish) ε hε
      have := hN N le_rfl
      have hnn : 0 ≤ K * tail N + tail (N + 1) := by
        apply add_nonneg <;> apply mul_nonneg
        · exact hK_nn
        · exact div_nonneg (mul_nonneg (pow_nonneg hK_nn N) hC₀) h1K.le
        · exact mul_nonneg (pow_nonneg hK_nn (N + 1)) hC₀
        · exact inv_nonneg.mpr h1K.le
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
      exact (hkey N).trans this.le)
  exact (eq_of_abs_sub_nonpos habs_le_zero).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Geometric decay of Picard differences by induction. -/
theorem picardIter_geometric (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    {T K M : ℝ} (hK_nn : 0 ≤ K)
    (hball : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ n t x| ≤ M)
    (hball_nn : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      0 ≤ picardIter p u₀ n t x)
    (hcont_iterates : ∀ n, HasContinuousSlices T (picardIter p u₀ n))
    (hmeas_iterates : ∀ n, HasJointMeasurability (picardIter p u₀ n))
    (hcontr : ∀ (u w : ℝ → intervalDomainPoint → ℝ) (d : ℝ),
      (∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M) →
      (∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ u t x) →
      (∀ t, 0 < t → t ≤ T → ∀ x, |w t x| ≤ M) →
      (∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ w t x) →
      HasContinuousSlices T u →
      HasContinuousSlices T w →
      HasJointMeasurability u →
      HasJointMeasurability w →
      (∀ t, 0 < t → t ≤ T → ∀ x, |u t x - w t x| ≤ d) →
      ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
        |intervalGradientDuhamelMap p u₀ u t x
          - intervalGradientDuhamelMap p u₀ w t x| ≤ K * d)
    {C₀ : ℝ} (_hC₀ : 0 ≤ C₀)
    (hbase_diff : ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ 1 t x - picardIter p u₀ 0 t x| ≤ C₀)
    (n : ℕ) :
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀ := by
  have _ := hK_nn
  induction n with
  | zero => simpa using hbase_diff
  | succ n ih =>
    intro t ht htT x
    calc |picardIter p u₀ (n + 2) t x - picardIter p u₀ (n + 1) t x|
        = |intervalGradientDuhamelMap p u₀ (picardIter p u₀ (n + 1)) t x
            - intervalGradientDuhamelMap p u₀ (picardIter p u₀ n) t x| := rfl
      _ ≤ K * (K ^ n * C₀) :=
          hcontr _ _ _ (hball (n + 1)) (hball_nn (n + 1))
            (hball n) (hball_nn n)
            (hcont_iterates (n + 1)) (hcont_iterates n)
            (hmeas_iterates (n + 1)) (hmeas_iterates n) ih t ht htT x
      _ = K ^ (n + 1) * C₀ := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Packaged output of the Picard iteration, exposing all side conditions. -/
structure GradientMildSolutionData (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) where
  T : ℝ
  hT : 0 < T
  M : ℝ
  hM : 0 < M
  u : ℝ → intervalDomainPoint → ℝ
  hmild : IntervalMildSolution p T u₀ u
  hbound : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M
  hnonneg : ∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ u t x
  hpos : ∀ t, 0 < t → t ≤ T → ∀ x, 0 < u t x
  hcont : HasContinuousSlices T u
  hmeas : HasJointMeasurability u
end Chemotaxis.IntervalMildPicard
end
end


