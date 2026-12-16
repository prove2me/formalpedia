-- Prove2me | Definitions.hex_bc.hex_90.Def_Chemotaxis_Paper1_WaveTrapProjectedCubeApproxData
-- name    : Chemotaxis_Paper1_WaveTrapProjectedCubeApproxData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:28.117191+00:00
-- url     : https://prove2.me/theorems/bc90dc2c-9877-53b7-9019-c7321d7e0310
-- title:
--   Finite cube approximation of the monotone wave trap
-- statement:
--   A continuous profile $u$ is restricted to $[-R,R]$ as an element of $C([-R,R])$ with the uniform metric. For $R>0$, locally uniform convergence of continuous profiles to a continuous limit gives convergence in this metric. An auxiliary criterion gives total boundedness of a pseudometric subset if every sequence in it has a subsequence converging in the ambient space, with no requirement that the limit belong to the subset. For a self-map of the monotone wave trap with parameters $\kappa$ and $M$, the restricted image consists of the restrictions of full image profiles. If every sequence of image profiles has a locally uniformly convergent subsequence, this restricted image is totally bounded for every $R>0$. For each $\varepsilon>0$, it admits a finite cover by open $\varepsilon$-balls centered in the restricted image itself.
--
--   For a finite family of centers $c_i$ in a pseudometric space, define the bumps, their sum, and the normalized weights by
--   $$b_i(x)=\max\{\varepsilon-d(x,c_i),0\},\qquad B(x)=\sum_i b_i(x),\qquad w_i(x)=\begin{cases}b_i(x)/B(x)&\text{if }B(x)>0,\\0&\text{otherwise}.\end{cases}$$
--   The bumps are nonnegative and are positive inside their respective open balls. Membership in any one of these balls makes $B$ positive. The weights lie in $[0,1]$, so their vector lies in the unit cube, and they sum to one wherever $B>0$. The bumps and their sum preserve convergence along arbitrary filters, as do the weights when the limiting sum is positive. If $B(x)>0$ and $w_i(x)>0$, then $d(x,c_i)<\varepsilon$. An auxiliary averaging estimate gives $|y-\sum_i w_i z_i|\le\eta$ whenever the real weights are nonnegative, sum to one, and satisfy $w_i|y-z_i|\le w_i\eta$ for every $i$.
--
--   At stage $N\in\mathbb N$, the interval radius is $N+1$ and the net radius is $(N+1)^{-1}$. Both are positive and the net radius tends to zero. The approximation data also include a conditional restriction agreeing with ordinary restriction for a continuous profile, a finite preliminary net, and a distinguished center yielding a nonempty finite set of indexed centers. The smoothed cube weights have a positive denominator, are nonnegative, and sum to one. Auxiliary facts describe convergence of the denominator and weights, convergence in the sum of absolute coordinate differences, control of individual coordinate differences by the cube norm, and comparison with simplex weights and their weighted profile sums. The local approximation error is nonnegative and tends to zero.
--
--   These objects provide finite-dimensional Schauder approximation data on expanding compact intervals. Full image profiles represent the net centers, and the weights allow their profiles to be averaged with a controlled local error.
-- source:
--   Chemotaxis/Paper1/WaveTrapProjectedCubeApproxData.lean, lines 13-756, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_a8.Def_Chemotaxis_Paper1_BrouwerCube
import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Set Filter Topology
noncomputable section
/-- Restrict a continuous profile to the compact interval `[-R, R]`, as a
continuous map with the uniform metric. -/
def profileRestrictIcc (R : ℝ) (u : ℝ → ℝ) (hu : Continuous u) :
    C(Set.Icc (-R) R, ℝ) where
  toFun x := u x.1
  continuous_toFun := hu.comp continuous_subtype_val
/-- Local-uniform convergence gives convergence in the uniform metric after
restricting to a fixed compact interval. -/
theorem tendsto_profileRestrictIcc_of_locallyUniform
    {seq : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hseqcont : ∀ n, Continuous (seq n)) (hucont : Continuous u)
    (hconv : LocallyUniformConverges seq u) :
    Tendsto (fun n => profileRestrictIcc R (seq n) (hseqcont n)) atTop
      (𝓝 (profileRestrictIcc R u hucont)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv R hR ε hε)
  refine ⟨N, ?_⟩
  intro n hnN
  have : Nonempty (Set.Icc (-R) R) := by
    refine ⟨⟨0, ?_⟩⟩
    constructor <;> linarith
  apply ContinuousMap.dist_lt_of_nonempty
  intro x
  have hx : (x : ℝ) ∈ Set.Icc (-R) R := x.2
  have h := hN n hnN (x : ℝ) hx
  simpa [profileRestrictIcc, Real.dist_eq, abs_sub_comm] using h
/-- A relative sequential compactness criterion for total boundedness.  The
limit of the convergent subsequence need not lie in the original set. -/
theorem totallyBounded_of_subseq_tendsto {α : Type*} [PseudoMetricSpace α]
    {s : Set α}
    (hseq : ∀ u : ℕ → α, (∀ n, u n ∈ s) →
      ∃ x : α, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => u (φ n)) atTop (𝓝 x)) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  by_contra hcover
  push Not at hcover
  have hfinite : ∀ t : Set α, t.Finite → ∃ c : α,
      c ∈ s ∧ ∀ y ∈ t, c ∉ Metric.ball y ε := by
    intro t ht
    have hnot : ¬ s ⊆ ⋃ y ∈ t, Metric.ball y ε := by
      intro hs
      exact hcover t ht hs
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨c, hc_s, hc_not⟩
    refine ⟨c, hc_s, ?_⟩
    intro y hy hball
    exact hc_not (by exact Set.mem_iUnion₂.mpr ⟨y, hy, hball⟩)
  obtain ⟨u, hu⟩ := seq_of_forall_finite_exists
    (P := fun c t => c ∈ s ∧ ∀ y ∈ t, c ∉ Metric.ball y ε) hfinite
  have hu_s : ∀ n, u n ∈ s := fun n => (hu n).1
  rcases hseq u hu_s with ⟨_x, φ, hφ, htend⟩
  have hcauchy : CauchySeq (fun n => u (φ n)) := htend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  rcases hcauchy ε hε with ⟨N, hN⟩
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  have hprev : u (φ N) ∈ u '' Iio (φ (N + 1)) := by
    exact ⟨φ N, hlt, rfl⟩
  have hnotball := (hu (φ (N + 1))).2 (u (φ N)) hprev
  have hdist : dist (u (φ N)) (u (φ (N + 1))) < ε := by
    exact hN N le_rfl (N + 1) (Nat.le_succ N)
  exact hnotball (by simpa [Metric.mem_ball, dist_comm] using hdist)
/-- The interval-restricted image set of a wave-trap self-map.  Centers in this
set have actual full-profile representatives in the monotone wave trap. -/
def waveTrapImageRestrictSet (κ M R : ℝ) (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u)) :
    Set C(Set.Icc (-R) R, ℝ) :=
  {g | ∃ u, ∃ hu : InMonotoneWaveTrapSet κ M u,
    g = profileRestrictIcc R (Tmap u) ((hmap u hu).trap.cunif_bdd.1)}
/-- The compact-range hypothesis implies total boundedness of every
interval-restricted image set. -/
theorem waveTrapImageRestrictSet_totallyBounded {κ M R : ℝ}
    {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hR : 0 < R)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap) :
    TotallyBounded (waveTrapImageRestrictSet κ M R Tmap hmap) := by
  apply totallyBounded_of_subseq_tendsto
  intro gseq hgseq
  choose u hu hgeq using hgseq
  rcases hcompact u hu with ⟨φ, hφ, U, hU, hconv⟩
  refine ⟨profileRestrictIcc R U hU.trap.cunif_bdd.1, φ, hφ, ?_⟩
  have htend := tendsto_profileRestrictIcc_of_locallyUniform
    (R := R) hR
    (seq := fun n => Tmap (u (φ n))) (u := U)
    (fun n => (hmap (u (φ n)) (hu (φ n))).trap.cunif_bdd.1)
    hU.trap.cunif_bdd.1 hconv
  exact htend.congr' (Eventually.of_forall fun n => by
    simpa [profileRestrictIcc] using (hgeq (φ n)).symm)
/-- Finite ε-net with centers in the actual restricted image set.  These centers
are the ones suitable for choosing full wave-trap profiles for a Schauder
partition-of-unity lift. -/
theorem exists_finite_eps_net_waveTrapImageRestrict {κ M R ε : ℝ}
    {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap) :
    ∃ s ⊆ waveTrapImageRestrictSet κ M R Tmap hmap,
      s.Finite ∧ waveTrapImageRestrictSet κ M R Tmap hmap ⊆
        ⋃ x ∈ s, Metric.ball x ε :=
  Metric.finite_approx_of_totallyBounded
    (waveTrapImageRestrictSet_totallyBounded hR hmap hcompact) ε hε
/-- Compactly supported linear bump used for the Schauder partition of unity. -/
def schauderBump {α : Type*} [PseudoMetricSpace α] (ε : ℝ) (center x : α) : ℝ :=
  max (ε - dist x center) 0
theorem schauderBump_nonneg {α : Type*} [PseudoMetricSpace α]
    (ε : ℝ) (center x : α) :
    0 ≤ schauderBump ε center x := by
  unfold schauderBump
  exact le_max_right _ _
theorem schauderBump_pos_of_mem_ball {α : Type*} [PseudoMetricSpace α]
    {ε : ℝ} {center x : α} (hx : x ∈ Metric.ball center ε) :
    0 < schauderBump ε center x := by
  unfold schauderBump
  rw [Metric.mem_ball] at hx
  exact lt_max_of_lt_left (sub_pos.mpr (by simpa [dist_comm] using hx))
def schauderBumpSum {α ι : Type*} [PseudoMetricSpace α] [Fintype ι]
    (ε : ℝ) (center : ι → α) (x : α) : ℝ :=
  ∑ i : ι, schauderBump ε (center i) x
theorem schauderBumpSum_pos_of_mem_ball {α ι : Type*}
    [PseudoMetricSpace α] [Fintype ι] {ε : ℝ} {center : ι → α} {x : α}
    {i₀ : ι} (hx : x ∈ Metric.ball (center i₀) ε) :
    0 < schauderBumpSum ε center x := by
  unfold schauderBumpSum
  exact Finset.sum_pos'
    (fun i _ => schauderBump_nonneg ε (center i) x)
    ⟨i₀, Finset.mem_univ i₀, schauderBump_pos_of_mem_ball hx⟩
def schauderBumpWeight {α ι : Type*} [PseudoMetricSpace α] [Fintype ι]
    (ε : ℝ) (center : ι → α) (x : α) (i : ι) : ℝ :=
  if _ : 0 < schauderBumpSum ε center x then
    schauderBump ε (center i) x / schauderBumpSum ε center x
  else
    0
theorem schauderBumpWeight_nonneg {α ι : Type*}
    [PseudoMetricSpace α] [Fintype ι]
    (ε : ℝ) (center : ι → α) (x : α) (i : ι) :
    0 ≤ schauderBumpWeight ε center x i := by
  by_cases hsum : 0 < schauderBumpSum ε center x
  · simp [schauderBumpWeight, hsum,
      div_nonneg (schauderBump_nonneg ε (center i) x) hsum.le]
  · simp [schauderBumpWeight, hsum]
theorem schauderBumpWeight_le_one {α ι : Type*}
    [PseudoMetricSpace α] [Fintype ι]
    (ε : ℝ) (center : ι → α) (x : α) (i : ι) :
    schauderBumpWeight ε center x i ≤ 1 := by
  by_cases hsum : 0 < schauderBumpSum ε center x
  · simp only [schauderBumpWeight, hsum, dite_true]
    rw [div_le_one hsum]
    unfold schauderBumpSum
    exact Finset.single_le_sum
      (fun j _ => schauderBump_nonneg ε (center j) x)
      (Finset.mem_univ i)
  · simp [schauderBumpWeight, hsum]
theorem sum_schauderBumpWeight_of_sum_pos {α ι : Type*}
    [PseudoMetricSpace α] [Fintype ι]
    {ε : ℝ} {center : ι → α} {x : α}
    (hsum : 0 < schauderBumpSum ε center x) :
    ∑ i : ι, schauderBumpWeight ε center x i = 1 := by
  simp only [schauderBumpWeight, dif_pos hsum]
  rw [← Finset.sum_div]
  unfold schauderBumpSum
  have hsum' : (∑ i, schauderBump ε (center i) x) ≠ 0 := by
    exact (by simpa [schauderBumpSum] using hsum : 0 <
      (∑ i, schauderBump ε (center i) x)).ne'
  rw [div_self hsum']
theorem schauderBumpWeightFin_mem_unitCube {α : Type*} [PseudoMetricSpace α]
    {n : ℕ} (ε : ℝ) (center : Fin n → α) (x : α) :
    (fun i : Fin n => schauderBumpWeight ε center x i) ∈
      Freudenthal.unitCube n := by
  intro i
  exact ⟨schauderBumpWeight_nonneg ε center x i,
    schauderBumpWeight_le_one ε center x i⟩
theorem tendsto_schauderBump {α β : Type*} [PseudoMetricSpace α]
    {l : Filter β} {xseq : β → α} {x : α}
    (hseq : Tendsto xseq l (𝓝 x)) (ε : ℝ) (center : α) :
    Tendsto (fun n => schauderBump ε center (xseq n)) l
      (𝓝 (schauderBump ε center x)) := by
  unfold schauderBump
  have hdist :
      Tendsto (fun n => dist (xseq n) center) l (𝓝 (dist x center)) :=
    ((continuous_id.dist continuous_const).tendsto x).comp hseq
  exact (tendsto_const_nhds.sub hdist).max tendsto_const_nhds
theorem tendsto_schauderBumpSum {α β ι : Type*}
    [PseudoMetricSpace α] [Fintype ι]
    {l : Filter β} {xseq : β → α} {x : α}
    (hseq : Tendsto xseq l (𝓝 x)) (ε : ℝ) (center : ι → α) :
    Tendsto (fun n => schauderBumpSum ε center (xseq n)) l
      (𝓝 (schauderBumpSum ε center x)) := by
  unfold schauderBumpSum
  exact tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_schauderBump hseq ε (center i))
theorem tendsto_schauderBumpWeight_of_sum_pos {α β ι : Type*}
    [PseudoMetricSpace α] [Fintype ι]
    {l : Filter β} {xseq : β → α} {x : α}
    (hseq : Tendsto xseq l (𝓝 x)) {ε : ℝ} {center : ι → α}
    (hsum : 0 < schauderBumpSum ε center x) (i : ι) :
    Tendsto (fun n => schauderBumpWeight ε center (xseq n) i) l
      (𝓝 (schauderBumpWeight ε center x i)) := by
  have hbump := tendsto_schauderBump hseq ε (center i)
  have hsum_tend := tendsto_schauderBumpSum hseq ε center
  have hsum_ne : schauderBumpSum ε center x ≠ 0 := hsum.ne'
  have hformula_lim :
      schauderBumpWeight ε center x i =
        schauderBump ε (center i) x / schauderBumpSum ε center x := by
    simp [schauderBumpWeight, hsum]
  have hdiv :
      Tendsto
        (fun n => schauderBump ε (center i) (xseq n) /
          schauderBumpSum ε center (xseq n)) l
        (𝓝 (schauderBump ε (center i) x /
          schauderBumpSum ε center x)) :=
    hbump.div hsum_tend hsum_ne
  have hev : ∀ᶠ n in l, 0 < schauderBumpSum ε center (xseq n) :=
    hsum_tend.eventually (Ioi_mem_nhds hsum)
  have hcongr :
      (fun n => schauderBump ε (center i) (xseq n) /
          schauderBumpSum ε center (xseq n)) =ᶠ[l]
        (fun n => schauderBumpWeight ε center (xseq n) i) := by
    filter_upwards [hev] with n hn
    simp [schauderBumpWeight, hn]
  exact Tendsto.congr' hcongr (by simpa [hformula_lim] using hdiv)
theorem dist_lt_of_schauderBumpWeight_pos {α ι : Type*}
    [PseudoMetricSpace α] [Fintype ι]
    {ε : ℝ} {center : ι → α} {x : α} {i : ι}
    (hsum : 0 < schauderBumpSum ε center x)
    (hw : 0 < schauderBumpWeight ε center x i) :
    dist x (center i) < ε := by
  have hbump_pos :
      0 < schauderBump ε (center i) x := by
    have hw' :
        0 < schauderBump ε (center i) x /
          schauderBumpSum ε center x := by
      simpa [schauderBumpWeight, hsum] using hw
    exact (div_pos_iff_of_pos_right hsum).mp hw'
  unfold schauderBump at hbump_pos
  by_contra hnot
  have hle : ε - dist x (center i) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hnot)
  have hmax : max (ε - dist x (center i)) 0 = 0 := max_eq_right hle
  linarith
lemma abs_sub_weighted_sum_le
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {y : ℝ}
    {z : ι → ℝ} {η : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1)
    (hterm : ∀ i, w i * |y - z i| ≤ w i * η) :
    |y - ∑ i : ι, w i * z i| ≤ η := by
  have hrewrite :
      y - ∑ i : ι, w i * z i =
        ∑ i : ι, w i * (y - z i) := by
    calc
      y - ∑ i : ι, w i * z i
          = (∑ i : ι, w i) * y - ∑ i : ι, w i * z i := by
              rw [hw_sum]
              ring
      _ = (∑ i : ι, w i * y) - ∑ i : ι, w i * z i := by
              rw [Finset.sum_mul]
      _ = ∑ i : ι, (w i * y - w i * z i) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ i : ι, w i * (y - z i) := by
              apply Finset.sum_congr rfl
              intro i _hi
              ring
  rw [hrewrite]
  calc
    |∑ i : ι, w i * (y - z i)|
        ≤ ∑ i : ι, |w i * (y - z i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w i * |y - z i| := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [abs_mul, abs_of_nonneg (hw_nonneg i)]
    _ ≤ ∑ i : ι, w i * η := by
          exact Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i : ι, w i) * η := by
          rw [Finset.sum_mul]
    _ = η := by rw [hw_sum, one_mul]
def projectedCubeRadius (N : ℕ) : ℝ :=
  (N + 1 : ℝ)
def projectedCubeNetRadius (N : ℕ) : ℝ :=
  ((N + 1 : ℝ))⁻¹
lemma projectedCubeRadius_pos (N : ℕ) : 0 < projectedCubeRadius N := by
  unfold projectedCubeRadius
  positivity
lemma projectedCubeNetRadius_pos (N : ℕ) :
    0 < projectedCubeNetRadius N := by
  unfold projectedCubeNetRadius
  positivity
lemma projectedCubeNetRadius_nonneg (N : ℕ) :
    0 ≤ projectedCubeNetRadius N :=
  (projectedCubeNetRadius_pos N).le
lemma projectedCubeNetRadius_tendsto :
    Tendsto projectedCubeNetRadius atTop (𝓝 0) := by
  have hsimpa := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [one_div] at hsimpa ⊢; exact hsimpa
def profileRestrictIccIf (R : ℝ) (u : ℝ → ℝ) :
    C(Set.Icc (-R) R, ℝ) := by
  classical
  exact if hu : Continuous u then profileRestrictIcc R u hu else 0
lemma profileRestrictIccIf_eq (R : ℝ) {u : ℝ → ℝ} (hu : Continuous u) :
    profileRestrictIccIf R u = profileRestrictIcc R u hu := by
  classical
  simp [profileRestrictIccIf, hu]
noncomputable def projectedCubeRawNet
    (κ M : ℝ) (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap)
    (N : ℕ) :
    Set C(Set.Icc (-(projectedCubeRadius N)) (projectedCubeRadius N), ℝ) :=
  Classical.choose
    (exists_finite_eps_net_waveTrapImageRestrict
      (κ := κ) (M := M) (R := projectedCubeRadius N)
      (ε := projectedCubeNetRadius N) (Tmap := Tmap)
      (projectedCubeRadius_pos N) (projectedCubeNetRadius_pos N)
      hmap hcompact)
lemma projectedCubeRawNet_finite
    {κ M : ℝ} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    {hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u)}
    {hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap}
    (N : ℕ) :
    (projectedCubeRawNet κ M Tmap hmap hcompact N).Finite :=
  (Classical.choose_spec
    (exists_finite_eps_net_waveTrapImageRestrict
      (κ := κ) (M := M) (R := projectedCubeRadius N)
      (ε := projectedCubeNetRadius N) (Tmap := Tmap)
      (projectedCubeRadius_pos N) (projectedCubeNetRadius_pos N)
      hmap hcompact)).2.1
noncomputable def projectedCubeBaseCenter
    (κ M : ℝ) (hM : 0 ≤ M)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (N : ℕ) :
    C(Set.Icc (-(projectedCubeRadius N)) (projectedCubeRadius N), ℝ) :=
  profileRestrictIcc (projectedCubeRadius N)
    (Tmap (fun _ : ℝ => 0))
    ((hmap (fun _ : ℝ => 0) (InMonotoneWaveTrapSet.zero hM)).trap.cunif_bdd.1)
noncomputable def projectedCubeNetSet
    (κ M : ℝ) (hM : 0 ≤ M)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap)
    (N : ℕ) :
    Set C(Set.Icc (-(projectedCubeRadius N)) (projectedCubeRadius N), ℝ) :=
  projectedCubeRawNet κ M Tmap hmap hcompact N ∪
    {projectedCubeBaseCenter κ M hM Tmap hmap N}
lemma projectedCubeNetSet_finite
    {κ M : ℝ} {hM : 0 ≤ M}
    {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    {hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u)}
    {hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap}
    (N : ℕ) :
    (projectedCubeNetSet κ M hM Tmap hmap hcompact N).Finite := by
  exact (projectedCubeRawNet_finite (hmap := hmap) (hcompact := hcompact) N).union
    (Set.finite_singleton _)
lemma projectedCubeNetSet_nonempty
    {κ M : ℝ} {hM : 0 ≤ M}
    {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    {hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u)}
    {hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap}
    (N : ℕ) :
    (projectedCubeNetSet κ M hM Tmap hmap hcompact N).Nonempty :=
  ⟨projectedCubeBaseCenter κ M hM Tmap hmap N, Or.inr rfl⟩
noncomputable def projectedCubeNetIndex
    (κ M : ℝ) (hM : 0 ≤ M)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap)
    (N : ℕ) : Type :=
  {g : C(Set.Icc (-(projectedCubeRadius N)) (projectedCubeRadius N), ℝ) //
    g ∈ projectedCubeNetSet κ M hM Tmap hmap hcompact N}
instance projectedCubeNetIndex_fintype
    (κ M : ℝ) (hM : 0 ≤ M)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap)
    (N : ℕ) :
    Fintype (projectedCubeNetIndex κ M hM Tmap hmap hcompact N) :=
  Set.Finite.fintype (projectedCubeNetSet_finite
    (hM := hM) (hmap := hmap) (hcompact := hcompact) N)
instance projectedCubeNetIndex_nonempty
    (κ M : ℝ) (hM : 0 ≤ M)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, InMonotoneWaveTrapSet κ M u →
      InMonotoneWaveTrapSet κ M (Tmap u))
    (hcompact : LocalUniformSequentiallyCompactRange
      (InMonotoneWaveTrapSet κ M) Tmap)
    (N : ℕ) :
    Nonempty (projectedCubeNetIndex κ M hM Tmap hmap hcompact N) :=
  let hne := projectedCubeNetSet_nonempty
    (hM := hM) (hmap := hmap) (hcompact := hcompact) N
  ⟨⟨Classical.choose hne, Classical.choose_spec hne⟩⟩
def smoothCubeWeightDenom {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (a i + c)
def smoothCubeWeight {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (i : Fin n) :
    ℝ :=
  (a i + c) / smoothCubeWeightDenom c a
lemma smoothCubeWeightDenom_pos {n : ℕ} {c : ℝ}
    {a : Fin n → ℝ} (hc : 0 < c) (ha : a ∈ Freudenthal.unitCube n)
    (hn : 0 < n) :
    0 < smoothCubeWeightDenom c a := by
  unfold smoothCubeWeightDenom
  exact Finset.sum_pos'
    (fun i _ => (add_pos_of_nonneg_of_pos (ha i).1 hc).le)
    ⟨⟨0, hn⟩, Finset.mem_univ _, add_pos_of_nonneg_of_pos (ha ⟨0, hn⟩).1 hc⟩
lemma smoothCubeWeight_nonneg {n : ℕ} {c : ℝ}
    {a : Fin n → ℝ} (hc : 0 < c) (ha : a ∈ Freudenthal.unitCube n)
    (i : Fin n) :
    0 ≤ smoothCubeWeight c a i := by
  unfold smoothCubeWeight
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.2
  exact div_nonneg (add_nonneg (ha i).1 hc.le)
    (smoothCubeWeightDenom_pos hc ha hn).le
lemma smoothCubeWeight_sum_eq_one {n : ℕ} {c : ℝ}
    {a : Fin n → ℝ} (hc : 0 < c) (ha : a ∈ Freudenthal.unitCube n)
    (hn : 0 < n) :
    ∑ i : Fin n, smoothCubeWeight c a i = 1 := by
  unfold smoothCubeWeight
  rw [← Finset.sum_div]
  have hden_ne : smoothCubeWeightDenom c a ≠ 0 :=
    (smoothCubeWeightDenom_pos hc ha hn).ne'
  exact div_self hden_ne
lemma tendsto_smoothCubeWeightDenom {β : Type*} {n : ℕ}
    {l : Filter β} {seq : β → Fin n → ℝ} {a : Fin n → ℝ}
    (hseq : Tendsto seq l (𝓝 a)) (c : ℝ) :
    Tendsto (fun m => smoothCubeWeightDenom c (seq m)) l
      (𝓝 (smoothCubeWeightDenom c a)) := by
  unfold smoothCubeWeightDenom
  exact tendsto_finsetSum Finset.univ
    (fun i _ => ((tendsto_pi_nhds.mp hseq i).add tendsto_const_nhds))
lemma tendsto_smoothCubeWeight {β : Type*} {n : ℕ} {c : ℝ}
    {l : Filter β} {seq : β → Fin n → ℝ} {a : Fin n → ℝ}
    (hseq : Tendsto seq l (𝓝 a)) (hc : 0 < c)
    (ha : a ∈ Freudenthal.unitCube n) (hn : 0 < n) (i : Fin n) :
    Tendsto (fun m => smoothCubeWeight c (seq m) i) l
      (𝓝 (smoothCubeWeight c a i)) := by
  unfold smoothCubeWeight
  have hnum :
      Tendsto (fun m => seq m i + c) l (𝓝 (a i + c)) :=
    (tendsto_pi_nhds.mp hseq i).add tendsto_const_nhds
  have hden := tendsto_smoothCubeWeightDenom hseq c
  exact hnum.div hden (smoothCubeWeightDenom_pos hc ha hn).ne'
lemma tendsto_smoothCubeWeight_abs_sum {β : Type*} {n : ℕ} {c : ℝ}
    {l : Filter β} {seq : β → Fin n → ℝ} {a : Fin n → ℝ}
    (hseq : Tendsto seq l (𝓝 a)) (hc : 0 < c)
    (ha : a ∈ Freudenthal.unitCube n) (hn : 0 < n) :
    Tendsto
      (fun m => ∑ i : Fin n, |smoothCubeWeight c (seq m) i -
        smoothCubeWeight c a i|) l (𝓝 0) := by
  have hsum :
      Tendsto
        (fun m => ∑ i : Fin n, |smoothCubeWeight c (seq m) i -
          smoothCubeWeight c a i|) l
        (𝓝 (∑ i : Fin n, |smoothCubeWeight c a i -
          smoothCubeWeight c a i|)) := by
    exact tendsto_finsetSum Finset.univ
      (fun i _ =>
        (((tendsto_smoothCubeWeight hseq hc ha hn i).sub
          tendsto_const_nhds).abs))
  simpa using hsum
lemma projectedCube_coord_abs_sub_le_of_norm {n : ℕ}
    {a b : Fin n → ℝ} {δ : ℝ} (h : ‖a - b‖ ≤ δ) (i : Fin n) :
    |a i - b i| ≤ δ := by
  have hcoord := norm_le_pi_norm (a - b) i
  exact le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using hcoord) h
lemma smoothCubeWeight_close_to_simplex_weights
    {n : ℕ} {c : ℝ} {a p : Fin n → ℝ}
    (hc : 0 ≤ c)
    (hp : p ∈ Freudenthal.unitCube n)
    (hp_sum : ∑ i : Fin n, p i = 1)
    (hcoord : ∀ i : Fin n, |a i - p i| ≤ c) :
    ∑ i : Fin n, |smoothCubeWeight c a i - p i| ≤
      (n : ℝ) * (2 * (n + 1 : ℝ) * c) := by
  let D := smoothCubeWeightDenom c a
  have hp_le_ac : ∀ i : Fin n, p i ≤ a i + c := by
    intro i
    have habs := abs_le.mp (hcoord i)
    linarith
  have hD_ge_one : 1 ≤ D := by
    have hsum_le : (∑ i : Fin n, p i) ≤ ∑ i : Fin n, (a i + c) :=
      Finset.sum_le_sum (fun i _ => hp_le_ac i)
    simpa [D, smoothCubeWeightDenom, hp_sum] using hsum_le
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge_one
  have hDsub_eq :
      D - 1 = ∑ i : Fin n, ((a i - p i) + c) := by
    calc
      D - 1 = (∑ i : Fin n, (a i + c)) - ∑ i : Fin n, p i := by
        simp [D, smoothCubeWeightDenom, hp_sum]
      _ = ∑ i : Fin n, ((a i + c) - p i) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ i : Fin n, ((a i - p i) + c) := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
  have hDsub_abs :
      |D - 1| ≤ (n : ℝ) * (2 * c) := by
    calc
      |D - 1| = |∑ i : Fin n, ((a i - p i) + c)| := by
        rw [hDsub_eq]
      _ ≤ ∑ i : Fin n, |(a i - p i) + c| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (|a i - p i| + c) := by
        apply Finset.sum_le_sum
        intro i _hi
        calc
          |(a i - p i) + c| ≤ |a i - p i| + |c| :=
            abs_add_le (a i - p i) c
          _ = |a i - p i| + c := by rw [abs_of_nonneg hc]
      _ ≤ ∑ i : Fin n, (c + c) := by
        apply Finset.sum_le_sum
        intro i _hi
        exact add_le_add (hcoord i) le_rfl
      _ = (n : ℝ) * (2 * c) := by
        rw [Finset.sum_const, Finset.card_fin]
        simp [nsmul_eq_mul]
        ring
  have hpoint :
      ∀ i : Fin n, |smoothCubeWeight c a i - p i| ≤
        2 * (n + 1 : ℝ) * c := by
    intro i
    let A := a i + c
    have hD_abs : |D| = D := abs_of_nonneg hD_pos.le
    have hdiv :
        |smoothCubeWeight c a i - p i| =
          |A - p i * D| / D := by
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      unfold smoothCubeWeight
      have hsub :
          (a i + c) / smoothCubeWeightDenom c a - p i =
            (A - p i * D) / D := by
        field_simp [hD_ne, A, D]
        ring
      rw [hsub, abs_div, hD_abs]
    have hdiv_le :
        |A - p i * D| / D ≤ |A - p i * D| := by
      rw [div_le_iff₀ hD_pos]
      have hnonneg : 0 ≤ |A - p i * D| := abs_nonneg _
      nlinarith
    have hnum_eq :
        A - p i * D = (a i - p i) + c - p i * (D - 1) := by
      simp [A]
      ring
    have hnum_bound :
        |A - p i * D| ≤ 2 * (n + 1 : ℝ) * c := by
      calc
        |A - p i * D|
            = |(a i - p i) + c - p i * (D - 1)| := by
                rw [hnum_eq]
        _ ≤ |(a i - p i) + c| + |p i * (D - 1)| :=
                by
                  simpa [sub_zero, zero_sub, abs_neg] using
                    abs_sub_le ((a i - p i) + c) 0 (p i * (D - 1))
        _ ≤ (|a i - p i| + c) + |p i| * |D - 1| := by
                gcongr
                · calc
                    |(a i - p i) + c| ≤ |a i - p i| + |c| :=
                      abs_add_le (a i - p i) c
                    _ = |a i - p i| + c := by rw [abs_of_nonneg hc]
                · rw [abs_mul]
        _ ≤ (c + c) + 1 * ((n : ℝ) * (2 * c)) := by
                have hpabs : |p i| ≤ 1 := by
                  rw [abs_of_nonneg (hp i).1]
                  exact (hp i).2
                exact add_le_add
                  (add_le_add (hcoord i) le_rfl)
                  (mul_le_mul hpabs hDsub_abs (abs_nonneg _) (by norm_num))
        _ ≤ 2 * (n + 1 : ℝ) * c := by
                ring_nf
                exact le_rfl
    exact le_trans (by rw [hdiv]; exact hdiv_le) hnum_bound
  calc
    ∑ i : Fin n, |smoothCubeWeight c a i - p i|
        ≤ ∑ _i : Fin n, (2 * (n + 1 : ℝ) * c) :=
          Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (n : ℝ) * (2 * (n + 1 : ℝ) * c) := by
          rw [Finset.sum_const, Finset.card_fin]
          norm_num [nsmul_eq_mul]
lemma abs_finset_weighted_profile_sum_sub_le
    {ι : Type*} [Fintype ι]
    {w v : ι → ℝ} {center : ι → ℝ → ℝ} {M : ℝ}
    {x : ℝ} (hcenter : ∀ i, |center i x| ≤ M) :
    |(∑ i : ι, w i • center i) x -
      (∑ i : ι, v i • center i) x| ≤
        M * ∑ i : ι, |w i - v i| := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrewrite :
      (∑ i : ι, w i * center i x) -
        (∑ i : ι, v i * center i x) =
          ∑ i : ι, (w i - v i) * center i x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hrewrite]
  calc
    |∑ i : ι, (w i - v i) * center i x|
        ≤ ∑ i : ι, |(w i - v i) * center i x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |w i - v i| * |center i x| := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [abs_mul]
    _ ≤ ∑ i : ι, |w i - v i| * M := by
          apply Finset.sum_le_sum
          intro i _hi
          exact mul_le_mul_of_nonneg_left (hcenter i) (abs_nonneg _)
    _ = (∑ i : ι, |w i - v i|) * M := by
          rw [Finset.sum_mul]
    _ = M * ∑ i : ι, |w i - v i| := by ring
def projectedCubeLocalError (M : ℝ) (N : ℕ) (R : ℝ) : ℝ :=
  if R ≤ projectedCubeRadius N then
    4 * projectedCubeNetRadius N
  else
    2 * M + 1
lemma projectedCubeLocalError_nonneg {M : ℝ} (hM : 0 ≤ M)
    (N : ℕ) (R : ℝ) :
    0 ≤ projectedCubeLocalError M N R := by
  unfold projectedCubeLocalError
  split_ifs
  · exact mul_nonneg (by norm_num) (projectedCubeNetRadius_nonneg N)
  · nlinarith
lemma projectedCubeLocalError_tendsto {M R : ℝ} :
    Tendsto (fun N => projectedCubeLocalError M N R) atTop (𝓝 0) := by
  have hev : ∀ᶠ N : ℕ in atTop, R ≤ projectedCubeRadius N := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt R
    refine eventually_atTop.mpr ⟨N0, ?_⟩
    intro N hN
    unfold projectedCubeRadius
    have hNR : R < (N0 : ℝ) := hN0
    have hN0N : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hsmall :
      Tendsto (fun N => 4 * projectedCubeNetRadius N) atTop (𝓝 0) := by
    simpa using projectedCubeNetRadius_tendsto.const_mul 4
  refine Tendsto.congr' ?_ hsmall
  filter_upwards [hev] with N hN
  simp [projectedCubeLocalError, hN]
end
end Chemotaxis.Paper1
end


