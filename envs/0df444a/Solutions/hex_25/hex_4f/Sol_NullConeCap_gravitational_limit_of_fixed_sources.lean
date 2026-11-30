-- Prove2me | solution 1 for NullConeCap.gravitational_limit_of_fixed_sources
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:25:34.872421+00:00
-- url     : https://prove2.me/submissions/01a07d01-17c5-4573-bdba-e1c41d622381

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
open MeasureTheory Filter
open scoped Topology


namespace NullConeCut
theorem finite_labels_of_bounded_weight {ι : Type*} (weight : ι → ℝ) {m B : ℝ}
    (positive : 0 < m) (floor : ∀ i, m ≤ weight i)
    (bounded : ∀ P : Finset ι, ∑ i ∈ P, weight i ≤ B) : Finite ι := by
  classical
  by_contra h
  let : Infinite ι := not_finite_iff_infinite.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (B / m)
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ι n
  apply ((div_lt_iff₀ positive).mp hn).not_ge
  calc
    (n : ℝ) * m = ∑ _i ∈ P, m := by simp [hP]
    _ ≤ ∑ i ∈ P, weight i := Finset.sum_le_sum (fun i _ => floor i)
    _ ≤ B := bounded P
end NullConeCut
namespace NullConeCap
open Filter
open scoped Topology
noncomputable section

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
/-- Only fixed-label convergence and one uniform bound on regulated finite tests
are used to pass the inequality to the exact cap. -/
theorem finite_test_bound_of_regulators {F : Filter κ} [F.NeBot]
    (column : κ → ι → E) (exactColumn : ι → E) (B : ℝ)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (bounded : ∀ᶠ a in F, ∀ P : Finset ι, ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ B)
    (P : Finset ι) : ∑ i ∈ P, ‖exactColumn i‖ ^ 2 ≤ B := by
  have h := tendsto_finsetSum P (fun i _ => (fixed i).norm.pow 2)
  exact le_of_tendsto h (bounded.mono fun a ha => ha P)

/-- In the doubled finite cut (D.22), distinct reflected right labels make the
columns orthogonal even when their outgoing cap vectors overlap. -/
theorem reflected_norm (v : ι → E) (orth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (S : Finset ι) : ‖∑ i ∈ S, v i‖ ^ 2 = ∑ i ∈ S, ‖v i‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hz : inner ℂ (v i) (∑ j ∈ S, v j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => orth i j (fun h => hi (h.symm ▸ hj))
    simp only [Finset.sum_insert hi]
    rw [@norm_add_sq ℂ, hz, ih]
    simp

theorem test_le_reflected_norm (v : ι → E) (S : Finset ι)
    (orth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (outside : ∀ i, i ∉ S → v i = 0) (P : Finset ι) :
    ∑ i ∈ P, ‖v i‖ ^ 2 ≤ ‖∑ i ∈ S, v i‖ ^ 2 := by
  classical
  rw [reflected_norm v orth]
  calc
    _ ≤ ∑ i ∈ P ∪ S, ‖v i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun i _ _ => sq_nonneg _)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun i _ hi => by simp [outside i hi])).symm


theorem covered_by_cycles {Cycle : Type*} (owner : ι → Cycle)
    (cut : Finset Cycle → Finset ι) (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (i : ι) : ∀ᶠ P in (atTop : Filter (Finset Cycle)), i ∈ cut P := by
  classical
  filter_upwards [eventually_ge_atTop ({owner i} : Finset Cycle)] with P h
  exact (members P i).2 (h (Finset.mem_singleton_self _))

def amplitude (X : E →L[ℂ] E) (v : E) : ℝ := (inner ℂ v (X v)).re

/-- Closed sewing for a bounded insertion from an independently regulated geometric
amplitude. Each regulated state is assembled from its finitely many physical
columns. This excludes an extra component invisible to all one-boundary tests.
Finite dimension and convergence of the physical cut net are both conclusions. -/
theorem signed_limit_of_regulated_cap {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (column : κ → ι → E) (exactColumn : ι → E)
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (Z B m : ℝ)
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (bounded : ∀ᶠ a in F, ‖state a‖ ^ 2 ≤ B)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (geometry : Tendsto (fun a => amplitude X (state a)) F (𝓝 Z)) :
    Finite ι ∧ Tendsto (fun P => amplitude X (∑ i ∈ cut P, exactColumn i)) atTop (𝓝 Z) := by
  classical
  have tests : ∀ᶠ a in F, ∀ P : Finset ι, ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ B := by
    filter_upwards [bounded] with a ha P
    rw [assemble a] at ha
    exact (test_le_reflected_norm (column a) (support a) (orth a) (outside a) P).trans ha
  have finite := NullConeCut.finite_labels_of_bounded_weight (fun i => ‖exactColumn i‖ ^ 2) hm floor
    (finite_test_bound_of_regulators column exactColumn B fixed tests)
  refine ⟨finite, ?_⟩
  let : Finite ι := finite
  let := Fintype.ofFinite ι
  have allCols (a : κ) : state a = ∑ i, column a i := by
    rw [assemble]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => outside a i hi)
  have hv : Tendsto state F (𝓝 (∑ i, exactColumn i)) := by
    simpa only [funext allCols] using (tendsto_finsetSum Finset.univ (fun i _ => fixed i))
  have hx : Tendsto (fun a => amplitude X (state a)) F (𝓝 (amplitude X (∑ i, exactColumn i))) :=
    (Complex.continuous_re.tendsto _).comp (hv.inner ((X.continuous.tendsto _).comp hv))
  have value : amplitude X (∑ i, exactColumn i) = Z := tendsto_nhds_unique hx geometry
  have net_all : ∀ᶠ P in (atTop : Filter (Finset Cycle)), cut P = Finset.univ := by
    have h := (Filter.eventually_all).2 (covered_by_cycles owner cut members)
    exact h.mono fun P hP => Finset.eq_univ_of_forall hP
  apply tendsto_const_nhds.congr'
  filter_upwards [net_all] with P hP
  rw [hP, value]

end
end NullConeCap
namespace NullConeCap
open Filter MeasureTheory
open scoped Topology
noncomputable section

def areaWeight (b σ s : ℝ) := Real.exp (-s) * Real.exp (-((s - b) ^ 2 / (2 * σ ^ 2)))
def lowerWeight (S b σ : ℝ) := Real.exp (-S - (S + |b|) ^ 2 / (2 * σ ^ 2))

theorem lowerWeight_pos (S b σ : ℝ) : 0 < lowerWeight S b σ := Real.exp_pos _

theorem area_weight_bounds {S b σ s : ℝ} (hs : s ∈ Set.Icc 0 S) (hσ : 0 < σ) :
    lowerWeight S b σ ≤ areaWeight b σ s ∧ areaWeight b σ s ≤ 1 := by
  obtain ⟨h0, hS⟩ := hs
  have hd : 0 < 2 * σ ^ 2 := by positivity
  have hsquare : (s-b) ^ 2 ≤ (S+|b|) ^ 2 :=
    sq_le_sq' (by linarith [le_abs_self b]) (by linarith [neg_abs_le b])
  have hdiv := div_le_div_of_nonneg_right hsquare hd.le
  unfold lowerWeight areaWeight
  rw [← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    exact sub_le_sub (neg_le_neg hS) hdiv
  · apply Real.exp_le_one_iff.mpr
    exact add_nonpos (neg_nonpos.mpr h0) (neg_nonpos.mpr (div_nonneg (sq_nonneg (s-b)) hd.le))

/-- A normalized state can have any spectral probability measure on the clock
window. No area eigenbasis or discrete spectrum is used. -/
theorem spectral_weight_bounds {S b σ : ℝ} (hσ : 0 < σ)
    (μ : Measure (Set.Icc (0 : ℝ) S)) [IsProbabilityMeasure μ] :
    lowerWeight S b σ ≤ ∫ s, areaWeight b σ s.1 ∂μ ∧
      (∫ s, areaWeight b σ s.1 ∂μ) ≤ 1 := by
  let g : Set.Icc (0 : ℝ) S → ℝ := fun s => areaWeight b σ s.1
  have bounds (s : Set.Icc (0 : ℝ) S) := area_weight_bounds (b := b) s.2 hσ
  have continuous_g : Continuous g := by unfold g areaWeight; fun_prop
  have integrable_g : Integrable g μ := (integrable_const (1 : ℝ)).mono'
    continuous_g.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((lowerWeight_pos S b σ).le.trans (bounds s).1)]
      exact (bounds s).2)
  constructor
  · simpa using integral_mono (μ := μ) (integrable_const (lowerWeight S b σ))
      integrable_g (fun s => (bounds s).1)
  · simpa using integral_mono (μ := μ) integrable_g (integrable_const (1 : ℝ))
      (fun s => (bounds s).2)

end
end NullConeCap

namespace NullConeCap
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sineCombination (A : Bool → Bool → ℝ) : ℝ :=
  (A true false + A false true - A true true - A false false) / 4

/-- The first argument of A selects the boosted or original right frame. -/
def signedSources (A : Bool → Bool → Bool → ℝ) (sourceFree δ : ℝ) : ℝ :=
  sineCombination (A true) - sineCombination (A false) - (δ/2) * sourceFree

theorem fixed_sources_limit {F : Filter κ} (A : κ → Bool → Bool → Bool → ℝ)
    (uncut : Bool → Bool → Bool → ℝ) (normSq : κ → ℝ) (Z₀ δ : ℝ)
    (sources : ∀ t l r, Tendsto (fun a => A a t l r) F (𝓝 (uncut t l r)))
    (zero : Tendsto normSq F (𝓝 Z₀)) :
    Tendsto (fun a => signedSources (A a) (normSq a) δ) F (𝓝 (signedSources uncut Z₀ δ)) := by
  have pair (t : Bool) : Tendsto (fun a => sineCombination (A a t)) F (𝓝 (sineCombination (uncut t))) :=
    ((((sources t true false).add (sources t false true)).sub (sources t true true)).sub
      (sources t false false)).div_const 4
  exact ((pair true).sub (pair false)).sub (tendsto_const_nhds.mul zero)

/-- A route to (5.38) from nine independently evaluated fixed geometries. The
source-free value also bounds the reflected regulator norm. No signed physical
cut limit, trace class, discrete area spectrum, or finite dimension is assumed. -/
theorem checked_gravitational_limit_of_fixed_sources {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    {S b σ : ℝ} (hσ : 0 < σ)
    (μ : ι → Measure (Set.Icc (0 : ℝ) S)) [∀ i, IsProbabilityMeasure (μ i)]
    (column : κ → ι → E) (exactColumn : ι → E)
    (capWeight : ∀ i, ‖exactColumn i‖ ^ 2 = ∫ s, areaWeight b σ s.1 ∂(μ i))
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (δ : ℝ)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (A : κ → Bool → Bool → Bool → ℝ) (uncut : Bool → Bool → Bool → ℝ) (Z₀ : ℝ)
    (sourceFree : Tendsto (fun a => ‖state a‖ ^ 2) F (𝓝 Z₀))
    (sources : ∀ t l r, Tendsto (fun a => A a t l r) F (𝓝 (uncut t l r)))
    (insertion : ∀ a, amplitude X (state a) = signedSources (A a) (‖state a‖ ^ 2) δ) :
    Finite ι ∧ Tendsto (fun P => amplitude X (∑ i ∈ cut P, exactColumn i)) atTop
      (𝓝 (signedSources uncut Z₀ δ)) := by
  have ceiling : ∀ᶠ a in F, ‖state a‖ ^ 2 ≤ Z₀+1 :=
    (sourceFree.eventually (gt_mem_nhds (show Z₀ < Z₀+1 by linarith))).mono fun _ h => h.le
  have floor i : lowerWeight S b σ ≤ ‖exactColumn i‖ ^ 2 := by
    rw [capWeight]
    exact (spectral_weight_bounds hσ (μ i)).1
  apply signed_limit_of_regulated_cap owner cut members column exactColumn support state X _
    (Z₀+1) (lowerWeight S b σ) (lowerWeight_pos S b σ) floor fixed ceiling orth outside assemble
  exact (fixed_sources_limit A uncut _ Z₀ δ sources sourceFree).congr' (Eventually.of_forall fun a => (insertion a).symm)

end
end NullConeCap


theorem solution {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]  {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    {S b σ : ℝ} (hσ : 0 < σ)
    (μ : ι → Measure (Set.Icc (0 : ℝ) S)) [∀ i, IsProbabilityMeasure (μ i)]
    (column : κ → ι → E) (exactColumn : ι → E)
    (capWeight : ∀ i, ‖exactColumn i‖ ^ 2 = ∫ s, ((Real.exp (-s.1)) * Real.exp (-((s.1 - b)^2 / (2 * σ^2)))) ∂(μ i))
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (δ : ℝ)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (A : κ → Bool → Bool → Bool → ℝ) (uncut : Bool → Bool → Bool → ℝ) (Z₀ : ℝ)
    (sourceFree : Tendsto (fun a => ‖state a‖ ^ 2) F (𝓝 Z₀))
    (sources : ∀ t l r, Tendsto (fun a => A a t l r) F (𝓝 (uncut t l r)))
    (insertion :
      let sine : (Bool → Bool → ℝ) → ℝ := fun B =>
        (B true false + B false true - B true true - B false false) / 4
      ∀ a, (inner ℂ (state a) (X (state a))).re =
        sine (A a true) - sine (A a false) - (δ / 2) * ‖state a‖ ^ 2) :
    let sine : (Bool → Bool → ℝ) → ℝ := fun B =>
        (B true false + B false true - B true true - B false false) / 4
    Finite ι ∧ Tendsto
      (fun P => let v := ∑ i ∈ cut P, exactColumn i; (inner ℂ v (X v)).re)
      atTop (𝓝 (sine (uncut true) - sine (uncut false) - (δ / 2) * Z₀)) := by
  exact NullConeCap.checked_gravitational_limit_of_fixed_sources owner cut members hσ μ column exactColumn capWeight fixed support state X δ orth outside assemble A uncut Z₀ sourceFree sources insertion
