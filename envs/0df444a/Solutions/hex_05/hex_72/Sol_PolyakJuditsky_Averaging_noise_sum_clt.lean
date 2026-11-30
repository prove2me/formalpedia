-- Prove2me | solution 1 for PolyakJuditsky.Averaging.noise_sum_clt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:29:48.943073+00:00
-- url     : https://prove2.me/submissions/9c4a3b01-2edd-42e2-b01d-54ba834e020a

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions
import Theorems.hex_03.hex_79.Thm_PolyakJuditsky_Averaging_tendstoInDistribution_multivariateGaussian_of_inner
import Theorems.hex_7a.hex_0a.Thm_PolyakJuditsky_Averaging_martingale_clt_conditional
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F6B
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
theorem tim_add [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ => a)) (hg : TendstoInMeasure P g atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hf hg ⊢
  intro ε hε
  have h1 := hf (ε / 2) (by linarith)
  have h2 := hg (ε / 2) (by linarith)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h3
  refine (measureReal_mono (s₂ := {x | ε / 2 ≤ dist (f n x) a} ∪ {x | ε / 2 ≤ dist (g n x) b})
    ?_).trans (measureReal_union_le _ _)
  intro x hx
  simp only [Set.mem_setOf_eq, Set.mem_union, Real.dist_eq] at hx ⊢
  by_contra hc
  push Not at hc
  have : |f n x + g n x - (a + b)| ≤ |f n x - a| + |g n x - b| := by
    rw [show f n x + g n x - (a + b) = (f n x - a) + (g n x - b) by ring]; exact abs_add_le _ _
  linarith [hc.1, hc.2]
theorem tim_const_mul [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {a : ℝ} (c : ℝ)
    (hf : TendstoInMeasure P f atTop (fun _ => a)) :
    TendstoInMeasure P (fun n ω => c * f n ω) atTop (fun _ => c * a) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hf ⊢
  intro ε hε
  have h1 := hf (ε / (|c| + 1)) (by positivity)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) h1
  intro x hx
  simp only [Set.mem_setOf_eq, Real.dist_eq] at hx ⊢
  rw [← mul_sub, abs_mul] at hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (f n x - a), abs_nonneg c]
theorem tim_sum [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (fun _ => a i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [not_le.2 hε]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact tim_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
theorem tim_cesaro [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {c : ℝ}
    (hZm : ∀ t, Measurable (Z t))
    (hZ : TendstoInMeasure P Z atTop (fun _ => c))
    (hbdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t, |Z t ω| ≤ M) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Z j ω) atTop
      (fun _ => c) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hZ ⊢
  intro ε hε
  set E : ℕ → Set Ω := fun K => {ω | ∃ t, (K : ℝ) < |Z t ω|} with hEdef
  have hEm : ∀ K, MeasurableSet (E K) := by
    intro K
    have : E K = ⋃ t, {ω | (K : ℝ) < |Z t ω|} := by ext ω; simp [hEdef]
    rw [this]
    exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const (hZm t).abs
  have hEanti : Antitone E := by
    intro K K' hKK' ω hω
    obtain ⟨t, ht⟩ := hω
    exact ⟨t, lt_of_le_of_lt (by exact_mod_cast hKK') ht⟩
  have hEnull : P (⋂ K, E K) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hbdd)
    intro ω hω
    simp only [Set.mem_iInter, hEdef, Set.mem_setOf_eq] at hω
    simp only [Set.mem_setOf_eq, not_exists, not_forall, not_le]
    intro M
    obtain ⟨t, ht⟩ := hω ⌈M⌉₊
    exact ⟨t, lt_of_le_of_lt (Nat.le_ceil M) ht⟩
  have hElim : Tendsto (fun K => P.real (E K)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P) (fun K => (hEm K).nullMeasurableSet) hEanti
      ⟨0, measure_ne_top _ _⟩
    rw [hEnull] at this
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    simpa [Function.comp_def, measureReal_def] using h2
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.1 hElim) (δ / 2) (by linarith)
  set K : ℕ := max K₀ ⌈|c|⌉₊ with hKdef
  have hKE : P.real (E K) < δ / 2 := by
    have := hK₀ K (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
    exact this
  have hcK : |c| ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  set Zc : ℕ → Ω → ℝ := fun t ω => max (-(K : ℝ)) (min (K : ℝ) (Z t ω)) with hZcdef
  have hZcm : ∀ t, Measurable (Zc t) := fun t =>
    measurable_const.max (measurable_const.min (hZm t))
  have hc1 : -(K : ℝ) ≤ c ∧ c ≤ K := abs_le.1 hcK
  have hZc1 : ∀ t ω, |Zc t ω - c| ≤ |Z t ω - c| := by
    intro t ω
    simp only [hZcdef]
    rcases le_total (Z t ω) K with h | h <;> rcases le_total (-(K : ℝ)) (Z t ω) with h' | h'
    · rw [min_eq_right h, max_eq_right h']
    · rw [min_eq_right h, max_eq_left h']
      rw [abs_le]; constructor <;> cases abs_cases (Z t ω - c) <;> linarith
    · rw [min_eq_left h, max_eq_right (by linarith)]
      rw [abs_le]; constructor <;> cases abs_cases (Z t ω - c) <;> linarith
    · have h0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
      have hz : Z t ω = K := by linarith
      rw [min_eq_left h, max_eq_right (by linarith), hz]
  have hZc2 : ∀ t ω, |Zc t ω - c| ≤ 2 * K := by
    intro t ω
    have h1 : -(K : ℝ) ≤ Zc t ω := le_max_left _ _
    have h2 : Zc t ω ≤ K := max_le (by linarith) (min_le_left _ _)
    rw [abs_le]; constructor <;> linarith
  have hZcE : ∀ t ω, ω ∉ E K → Zc t ω = Z t ω := by
    intro t ω hω
    simp only [hEdef, Set.mem_setOf_eq, not_exists, not_lt] at hω
    have := abs_le.1 (hω t)
    simp only [hZcdef]
    rw [min_eq_right this.2, max_eq_right this.1]
  have hint : ∀ t, Integrable (fun ω => |Zc t ω - c|) P := fun t =>
    Integrable.of_bound (((hZcm t).sub measurable_const).abs.aestronglyMeasurable) (2 * K)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hZc2 t ω)
  set e : ℕ → ℝ := fun t => ∫ ω, |Zc t ω - c| ∂P with hedef
  have he0 : ∀ t, 0 ≤ e t := fun t => integral_nonneg fun ω => abs_nonneg _
  have he : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 (hZ (η / 2) (by linarith))) (η / (4 * (K + 1)))
      (by positivity)
    refine ⟨T, fun t ht => ?_⟩
    have hT' := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hT'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 t)]
    have hpt : ∀ ω, |Zc t ω - c| ≤ η / 2 + 2 * K *
        Set.indicator {x | η / 2 ≤ dist (Z t x) c} (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hω : η / 2 ≤ dist (Z t ω) c
      · rw [Set.indicator_of_mem (by exact hω)]
        have := hZc2 t ω; linarith
      · rw [Set.indicator_of_notMem (by exact hω)]
        rw [Real.dist_eq] at hω
        have := hZc1 t ω; linarith
    have hmeasS : MeasurableSet {x | η / 2 ≤ dist (Z t x) c} :=
      measurableSet_le measurable_const ((hZm t).dist measurable_const)
    calc e t ≤ ∫ ω, (η / 2 + 2 * K * Set.indicator {x | η / 2 ≤ dist (Z t x) c}
          (fun _ => (1 : ℝ)) ω) ∂P := by
          refine integral_mono (hint t) ?_ hpt
          exact (integrable_const _).add ((integrable_const (1:ℝ)).indicator hmeasS |>.const_mul _)
      _ = η / 2 + 2 * K * P.real {x | η / 2 ≤ dist (Z t x) c} := by
          rw [integral_add (integrable_const _)
            (((integrable_const (1:ℝ)).indicator hmeasS).const_mul _), integral_const,
            integral_const_mul, integral_indicator hmeasS, setIntegral_const]
          simp
      _ < η := by
          have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
          have : 2 * K * P.real {x | η / 2 ≤ dist (Z t x) c} ≤ 2 * K * (η / (4 * (K + 1))) :=
            mul_le_mul_of_nonneg_left hT'.le (by positivity)
          have h2 : 2 * K * (η / (4 * (K + 1))) < η / 2 := by
            rw [show 2 * (K:ℝ) * (η / (4 * (K + 1))) = η / 2 * (K / (K + 1)) by field_simp; ring]
            have : (K:ℝ) / (K + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
            nlinarith
          linarith
  have hces := he.cesaro
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hces) (ε * δ / 2) (by positivity)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn' := hn₀ n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hn'
  have hsum0 : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, e j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => he0 j)
  rw [abs_of_nonneg hsum0] at hn'
  set A : Ω → ℝ := fun ω => |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Zc j ω - c| with hAdef
  have hAint : Integrable A P := by
    refine Integrable.of_bound (((measurable_const.mul (Finset.measurable_sum _
      fun j _ => hZcm j)).sub measurable_const).abs.aestronglyMeasurable) (2 * K)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    try simp only [hAdef]
    rw [show (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Zc j ω - c
        = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (Zc j ω - c) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_sub]; field_simp]
    rw [abs_mul, abs_of_pos (inv_pos.2 hnpos)]
    calc (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, (Zc j ω - c)|
        ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, |Zc j ω - c| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hZc2 j ω) (by positivity)
      _ = 2 * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hAle : ∫ ω, A ω ∂P ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, e j := by
    have hpt : ∀ ω, A ω ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, |Zc j ω - c| := by
      intro ω
      try simp only [hAdef]
      rw [show (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Zc j ω - c
          = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (Zc j ω - c) by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_sub]; field_simp]
      rw [abs_mul, abs_of_pos (inv_pos.2 hnpos)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    calc ∫ ω, A ω ∂P ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, |Zc j ω - c| ∂P :=
          integral_mono hAint ((integrable_finset_sum _ fun j _ => hint j).const_mul _) hpt
      _ = _ := by rw [integral_const_mul, integral_finset_sum _ fun j _ => hint j]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => abs_nonneg _)
    hAint ε
  have hsub : {x | ε ≤ dist ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Z j x) c} ⊆
      {x | ε ≤ A x} ∪ E K := by
    intro x hx
    by_cases hxE : x ∈ E K
    · exact Or.inr hxE
    · left
      simp only [Set.mem_setOf_eq, Real.dist_eq] at hx ⊢
      try simp only [hAdef]
      rwa [Finset.sum_congr rfl fun j _ => hZcE j x hxE]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc P.real {x | ε ≤ dist ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Z j x) c}
      ≤ P.real ({x | ε ≤ A x} ∪ E K) := measureReal_mono hsub
    _ ≤ P.real {x | ε ≤ A x} + P.real (E K) := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hKE
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        have : ε * P.real {x | ε ≤ A x} < ε * (δ / 2) := by linarith
        nlinarith
    _ = δ := by ring
open PolyakJuditsky.Averaging
theorem inner_eq_sum {N : ℕ} (v x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ v x = ∑ a, v a * x a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
theorem inner_matApply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (u x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ u (matApply B x) =
      inner ℝ (WithLp.toLp 2 (fun a => ∑ i, u i * B i a) : EuclideanSpace ℝ (Fin N)) x := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [matApply, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
  try simp only [PiLp.toLp_apply]
  ring
theorem quad_eq {N : ℕ} (B S : Matrix (Fin N) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    ∑ a, ∑ b, (∑ i, u i * B i a) * (∑ i, u i * B i b) * S a b =
      ∑ i, ∑ j, u i * (B * S * B.transpose) i j * u j := by
  set w := WithLp.ofLp u
  have e1 : ∑ a, ∑ b, (∑ i, w i * B i a) * (∑ i, w i * B i b) * S a b
      = dotProduct (Matrix.vecMul w B) (Matrix.mulVec S (Matrix.vecMul w B)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have e2 : ∑ i, ∑ j, w i * (B * S * B.transpose) i j * w j
      = dotProduct w (Matrix.mulVec (B * S * B.transpose) w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  rw [e1, e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  simp only [Matrix.dotProduct_mulVec]
theorem var_part {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (hξ : LinearNoiseAssumptions P ℱ ξ S) (v : EuclideanSpace ℝ (Fin N)) :
    TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, P[fun ω' => inner ℝ v (ξ (j + 1) ω') ^ 2 | ℱ j] ω)
      atTop (fun _ => ∑ a, ∑ b, v a * v b * S a b) := by
  have hξm : ∀ t, Measurable (ξ t) := fun t => (hξ.adapted t).mono (ℱ.le t) le_rfl
  have hco : ∀ t a, MemLp (fun ω => ξ t ω a) 2 P := fun t a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hξ.memLp t)
  have hprod : ∀ t a b, Integrable (fun ω => ξ t ω a * ξ t ω b) P := fun t a b =>
    (hco t a).integrable_mul (hco t b)
  have hsqi : ∀ t, Integrable (fun ω => ‖ξ t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (hξ.memLp t).1).1 (hξ.memLp t)
  have hdL2 : ∀ t, MemLp (fun ω => inner ℝ v (ξ t ω)) 2 P := fun t =>
    (innerSL ℝ v).comp_memLp' (hξ.memLp t)
  have hdsq : ∀ t, Integrable (fun ω => inner ℝ v (ξ t ω) ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq (hdL2 t).1).1 (hdL2 t)
  set Z : ℕ → Ω → ℝ := fun j => P[fun ω' => inner ℝ v (ξ (j + 1) ω') ^ 2 | ℱ j] with hZdef
  have hexp : ∀ j, Z j =ᵐ[P] fun ω => ∑ a, ∑ b, v a * v b *
      P[fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b | ℱ j] ω := by
    intro j
    have hfun : (fun ω' => inner ℝ v (ξ (j + 1) ω') ^ 2) =
        ∑ a, ∑ b, (v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) := by
      funext ω'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inner_eq_sum, sq,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    have h1 : P[∑ a, ∑ b, (v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) | ℱ j]
        =ᵐ[P] ∑ a, P[∑ b, (v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) | ℱ j] :=
      condExp_finsetSum
        (f := fun a => ∑ b, (v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b))
        (fun a _ => integrable_finset_sum' _ fun b _ => (hprod (j + 1) a b).smul (v a * v b)) _
    have h2 : ∀ a, P[∑ b, (v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) | ℱ j]
        =ᵐ[P] ∑ b, P[(v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) | ℱ j] :=
      fun a => condExp_finsetSum
        (f := fun b => (v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b))
        (fun b _ => (hprod (j + 1) a b).smul (v a * v b)) _
    have h3 : ∀ a b, P[(v a * v b) • (fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) | ℱ j]
        =ᵐ[P] (v a * v b) • P[(fun ω' => ξ (j + 1) ω' a * ξ (j + 1) ω' b) | ℱ j] :=
      fun a b => condExp_smul _ _ _
    have h2' := ae_all_iff.2 h2
    have h3' := ae_all_iff.2 (fun a => ae_all_iff.2 (h3 a))
    simp only [hZdef]
    rw [hfun]
    filter_upwards [h1, h2', h3'] with ω e1 e2 e3
    rw [e1, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [e2 a, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [e3 a b]
    rfl
  have hZconv : TendstoInMeasure P Z atTop (fun _ => ∑ a, ∑ b, v a * v b * S a b) := by
    have h := tim_sum (P := P) Finset.univ (fun a _ => tim_sum (P := P) Finset.univ
      (fun b _ => tim_const_mul (P := P) (v a * v b) (hξ.condCov a b)))
    exact h.congr (fun j => (hexp j).symm) (ae_of_all _ fun _ => rfl)
  have hZm : ∀ j, Measurable (Z j) := fun j =>
    (stronglyMeasurable_condExp.mono (ℱ.le j)).measurable
  have hZbdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t, |Z t ω| ≤ M := by
    have hnn : ∀ j, 0 ≤ᵐ[P] Z j := fun j => condExp_nonneg (ae_of_all _ fun ω => by positivity)
    have hle : ∀ j, Z j ≤ᵐ[P] fun ω => ‖v‖ ^ 2 * P[fun ω' => ‖ξ (j + 1) ω'‖ ^ 2 | ℱ j] ω := by
      intro j
      have hm := condExp_mono (m := ℱ j) (hdsq (j + 1)) ((hsqi (j + 1)).const_mul (‖v‖ ^ 2))
        (ae_of_all _ fun ω => by
          have h1 := abs_real_inner_le_norm v (ξ (j + 1) ω)
          have h2 : inner ℝ v (ξ (j + 1) ω) ^ 2 ≤ (‖v‖ * ‖ξ (j + 1) ω‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          simp only; rw [mul_pow] at h2; exact h2)
      have hs := condExp_smul (μ := P) (‖v‖ ^ 2) (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2) (ℱ j)
      filter_upwards [hm, hs] with ω e1 e2
      simp only [hZdef]
      refine e1.trans (le_of_eq ?_)
      have : (fun ω' => ‖v‖ ^ 2 * ‖ξ (j + 1) ω'‖ ^ 2) = (‖v‖ ^ 2) • (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2) := by
        funext; simp
      rw [this, e2]; rfl
    filter_upwards [ae_all_iff.2 hnn, ae_all_iff.2 hle, hξ.condVar_bdd] with ω e1 e2 ⟨M, hM⟩
    refine ⟨‖v‖ ^ 2 * M, fun t => ?_⟩
    rw [abs_of_nonneg (e1 t)]
    exact (e2 t).trans (mul_le_mul_of_nonneg_left (hM t) (by positivity))
  exact tim_cesaro hZm hZconv hZbdd
theorem lind_part {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (hξ : LinearNoiseAssumptions P ℱ ξ S) (v : EuclideanSpace ℝ (Fin N)) (ε : ℝ) (hε : 0 < ε) :
    TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[Set.indicator {ω' | ε * Real.sqrt n < |inner ℝ v (ξ (j + 1) ω')|}
          (fun ω' => inner ℝ v (ξ (j + 1) ω') ^ 2) | ℱ j] ω)
      atTop (fun _ => 0) := by
  classical
  have hξm : ∀ t, Measurable (ξ t) := fun t => (hξ.adapted t).mono (ℱ.le t) le_rfl
  have hsqi : ∀ t, Integrable (fun ω => ‖ξ t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (hξ.memLp t).1).1 (hξ.memLp t)
  have hdL2 : ∀ t, MemLp (fun ω => inner ℝ v (ξ t ω)) 2 P := fun t =>
    (innerSL ℝ v).comp_memLp' (hξ.memLp t)
  have hdsq : ∀ t, Integrable (fun ω => inner ℝ v (ξ t ω) ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq (hdL2 t).1).1 (hdL2 t)
  have hdmeas : ∀ t, Measurable (fun ω => inner ℝ v (ξ t ω)) := fun t =>
    (continuous_const.inner continuous_id).measurable.comp (hξm t)
  set W : ℝ := ‖v‖ + 1 with hWdef
  have hW0 : 0 < W := by positivity
  set L : ℕ → ℕ → Ω → ℝ := fun n j =>
    P[Set.indicator {ω' | ε * Real.sqrt n < |inner ℝ v (ξ (j + 1) ω')|}
      (fun ω' => inner ℝ v (ξ (j + 1) ω') ^ 2) | ℱ j] with hLdef
  set Q : ℝ → ℕ → Ω → ℝ := fun C j =>
    P[Set.indicator {ω' | C < ‖ξ (j + 1) ω'‖} (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2) | ℱ j] with hQdef
  set Vv : ℕ → Ω → ℝ := fun j => P[fun ω' => ‖ξ (j + 1) ω'‖ ^ 2 | ℱ j] with hVdef
  have hindQ : ∀ C j, Integrable
      (Set.indicator {ω' | C < ‖ξ (j + 1) ω'‖} (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2)) P := fun C j =>
    (hsqi (j + 1)).indicator (measurableSet_lt measurable_const (hξm (j + 1)).norm)
  have hindL : ∀ (n : ℕ) j, Integrable
      (Set.indicator {ω' | ε * Real.sqrt n < |inner ℝ v (ξ (j + 1) ω')|}
        (fun ω' => inner ℝ v (ξ (j + 1) ω') ^ 2)) P := fun n j =>
    (hdsq (j + 1)).indicator (measurableSet_lt measurable_const (hdmeas (j + 1)).abs)
  have hVm : ∀ j, Measurable (Vv j) := fun j =>
    (stronglyMeasurable_condExp.mono (ℱ.le j)).measurable
  have hQm : ∀ C j, Measurable (Q C j) := fun C j =>
    (stronglyMeasurable_condExp.mono (ℱ.le j)).measurable
  have hF1 : ∀ᵐ ω ∂P, ∀ n j, 0 ≤ L n j ω := ae_all_iff.2 fun n => ae_all_iff.2 fun j =>
    condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => by positivity) _)
  have hF2 : ∀ᵐ ω ∂P, ∀ (n : ℕ) j, L n j ω ≤ W ^ 2 * Q (ε * Real.sqrt n / W) j ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    have hm := condExp_mono (m := ℱ j) (hindL n j)
      ((hindQ (ε * Real.sqrt n / W) j).const_mul (W ^ 2)) (ae_of_all _ fun ω => by
        beta_reduce
        by_cases h : ε * Real.sqrt n < |inner ℝ v (ξ (j + 1) ω)|
        · rw [Set.indicator_of_mem (show ω ∈ {ω' | ε * Real.sqrt n < |inner ℝ v (ξ (j + 1) ω')|}
            from h)]
          have hcs := abs_real_inner_le_norm v (ξ (j + 1) ω)
          have hx0 := norm_nonneg (ξ (j + 1) ω)
          have hle : |inner ℝ v (ξ (j + 1) ω)| ≤ W * ‖ξ (j + 1) ω‖ := by
            refine hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hx0)
          have hlt : ε * Real.sqrt n / W < ‖ξ (j + 1) ω‖ := by
            rw [div_lt_iff₀ hW0]; linarith
          rw [Set.indicator_of_mem (show ω ∈ {ω' | ε * Real.sqrt n / W < ‖ξ (j + 1) ω'‖} from hlt)]
          have h2 : inner ℝ v (ξ (j + 1) ω) ^ 2 ≤ (W * ‖ξ (j + 1) ω‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          rw [mul_pow] at h2; exact h2
        · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ε * Real.sqrt n < |inner ℝ v (ξ (j + 1) ω')|}
            from h)]
          exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _))
    have hs := condExp_smul (μ := P) (W ^ 2)
      (Set.indicator {ω' | ε * Real.sqrt n / W < ‖ξ (j + 1) ω'‖} (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2))
      (ℱ j)
    filter_upwards [hm, hs] with ω e1 e2
    refine e1.trans (le_of_eq ?_)
    have : (fun ω' => W ^ 2 * Set.indicator {ω' | ε * Real.sqrt n / W < ‖ξ (j + 1) ω'‖}
        (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2) ω') = (W ^ 2) • (Set.indicator
          {ω' | ε * Real.sqrt n / W < ‖ξ (j + 1) ω'‖} (fun ω' => ‖ξ (j + 1) ω'‖ ^ 2)) := by
      funext; simp
    rw [this, e2]; rfl
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε' hε'
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η : ℝ := ε' / (4 * W ^ 2) with hηdef
  have hη0 : 0 < η := by positivity
  obtain ⟨C₀, hC₀⟩ := hξ.lindeberg η hη0 (δ / 4) (by positivity)
  set C : ℝ := max C₀ 0 with hCdef
  have hA := hC₀ C (le_max_left _ _)
  have hF3 : ∀ᵐ ω ∂P, ∀ (n : ℕ) j, C ≤ ε * Real.sqrt n / W →
      Q (ε * Real.sqrt n / W) j ω ≤ Q C j ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    by_cases hc : C ≤ ε * Real.sqrt n / W
    · filter_upwards [condExp_mono (m := ℱ j) (hindQ (ε * Real.sqrt n / W) j) (hindQ C j)
        (ae_of_all _ fun ω => by
          beta_reduce
          by_cases h : ε * Real.sqrt n / W < ‖ξ (j + 1) ω‖
          · rw [Set.indicator_of_mem (show ω ∈ {ω' | ε * Real.sqrt n / W < ‖ξ (j + 1) ω'‖} from h),
              Set.indicator_of_mem (show ω ∈ {ω' | C < ‖ξ (j + 1) ω'‖} from lt_of_le_of_lt hc h)]
          · rw [Set.indicator_of_notMem
              (show ω ∉ {ω' | ε * Real.sqrt n / W < ‖ξ (j + 1) ω'‖} from h)]
            exact Set.indicator_nonneg (fun _ _ => by positivity) _)] with ω h _
      exact h
    · exact ae_of_all _ fun ω h => absurd h hc
  have hF4 : ∀ᵐ ω ∂P, ∀ j, Q C j ω ≤ Vv j ω := ae_all_iff.2 fun j =>
    condExp_mono (m := ℱ j) (hindQ C j) (hsqi (j + 1)) (ae_of_all _ fun ω =>
      Set.indicator_le_self' (fun _ _ => by positivity) ω)
  set G : ℕ → Set Ω := fun K => {ω | (∀ j, Vv j ω ≤ K) ∧ ∀ t, K ≤ t → Q C t ω ≤ η} with hGdef
  have hGm : ∀ K, MeasurableSet (G K) := by
    intro K
    have : G K = (⋂ j, {ω | Vv j ω ≤ K}) ∩ ⋂ t, ⋂ (_ : K ≤ t), {ω | Q C t ω ≤ η} := by
      ext ω; simp [hGdef]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_le (hVm j) measurable_const).inter
      (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
        measurableSet_le (hQm C t) measurable_const)
  have hGmono : Monotone G := by
    intro K K' hKK' ω hω
    refine ⟨fun j => (hω.1 j).trans (by exact_mod_cast hKK'), fun t ht => hω.2 t (hKK'.trans ht)⟩
  have hInter : P (⋂ K, (G K)ᶜ) ≤ ENNReal.ofReal (δ / 4) := by
    have hsub : (⋂ K, (G K)ᶜ) ⊆ {ω | ∃ᶠ t in atTop, η < Q C t ω} ∪
        {ω | ¬ ∃ M : ℝ, ∀ t, Vv t ω ≤ M} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Filter.not_frequently,
        not_lt] at hc
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hc.1
      obtain ⟨M, hM⟩ := hc.2
      have hmem := Set.mem_iInter.1 hω (max T ⌈M⌉₊)
      apply hmem
      refine ⟨fun j => (hM j).trans ?_, fun t ht => hT t (le_trans (le_max_left _ _) ht)⟩
      exact (Nat.le_ceil M).trans (by exact_mod_cast le_max_right _ _)
    have hnull : P {ω | ¬ ∃ M : ℝ, ∀ t, Vv t ω ≤ M} = 0 := ae_iff.1 hξ.condVar_bdd
    calc P (⋂ K, (G K)ᶜ) ≤ P ({ω | ∃ᶠ t in atTop, η < Q C t ω} ∪
          {ω | ¬ ∃ M : ℝ, ∀ t, Vv t ω ≤ M}) := measure_mono hsub
      _ ≤ P {ω | ∃ᶠ t in atTop, η < Q C t ω} + P {ω | ¬ ∃ M : ℝ, ∀ t, Vv t ω ≤ M} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 4) := by rw [hnull, add_zero]; exact hA
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := fun K => (G K)ᶜ)
    (fun K => (hGm K).compl.nullMeasurableSet) (fun K K' h => Set.compl_subset_compl.2 (hGmono h))
    ⟨0, measure_ne_top _ _⟩
  have hlt : P (⋂ K, (G K)ᶜ) < ENNReal.ofReal (δ / 2) :=
    lt_of_le_of_lt hInter (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith))
  obtain ⟨K, hK⟩ := (Filter.Tendsto.eventually_lt_const hlt hlim).exists
  have hKreal : P.real (G K)ᶜ < δ / 2 := ENNReal.toReal_lt_of_lt_ofReal hK
  have hgood : ∀ᵐ ω ∂P, (∀ n j, 0 ≤ L n j ω) ∧
      (∀ (n : ℕ) j, L n j ω ≤ W ^ 2 * Q (ε * Real.sqrt n / W) j ω) ∧
      (∀ (n : ℕ) j, C ≤ ε * Real.sqrt n / W → Q (ε * Real.sqrt n / W) j ω ≤ Q C j ω) ∧
      (∀ j, Q C j ω ≤ Vv j ω) := by
    filter_upwards [hF1, hF2, hF3, hF4] with ω e1 e2 e3 e4 using ⟨e1, e2, e3, e4⟩
  have hbad := ae_iff.1 hgood
  set Bd := {ω | ¬ ((∀ n j, 0 ≤ L n j ω) ∧
      (∀ (n : ℕ) j, L n j ω ≤ W ^ 2 * Q (ε * Real.sqrt n / W) j ω) ∧
      (∀ (n : ℕ) j, C ≤ ε * Real.sqrt n / W → Q (ε * Real.sqrt n / W) j ω ≤ Q C j ω) ∧
      (∀ j, Q C j ω ≤ Vv j ω))} with hBd
  have hBdr : P.real Bd = 0 := by rw [measureReal_def, hbad]; rfl
  set n₁ : ℕ := ⌈(C * W / ε) ^ 2⌉₊ with hn₁
  set n₂ : ℕ := ⌈4 * W ^ 2 * (K : ℝ) ^ 2 / ε'⌉₊ + 1 with hn₂
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_of_max_le_left hn
  have hn2 : n₂ ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (by simp [hn₂]) hn2
    exact_mod_cast this
  have hCn : C ≤ ε * Real.sqrt n / W := by
    have h1 : (C * W / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn1)
    have h2 : C * W / ε ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h1
    rw [le_div_iff₀ hW0]
    rw [div_le_iff₀ hε] at h2
    linarith
  have hKn : W ^ 2 * (K : ℝ) ^ 2 / n < ε' / 4 := by
    have h1 : 4 * W ^ 2 * (K : ℝ) ^ 2 / ε' < n := by
      have := Nat.le_ceil (4 * W ^ 2 * (K : ℝ) ^ 2 / ε')
      have h3 : ((n₂ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn2
      rw [hn₂] at h3
      push_cast at h3
      linarith
    rw [div_lt_iff₀ hε'] at h1
    rw [div_lt_iff₀ hnpos]
    linarith
  have hsub : {x | ε' ≤ dist ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, L n j x) 0} ⊆ (G K)ᶜ ∪ Bd := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hBd, Set.mem_setOf_eq] at hc
    obtain ⟨hGK, g1, g2, g3, g4⟩ := hc
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hω
    have hterm : ∀ j, L n j ω ≤ W ^ 2 * ((K : ℝ) * (if j < K then 1 else 0) + η) := by
      intro j
      refine (g2 n j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (g3 n j hCn).trans ?_
      by_cases hj : j < K
      · rw [if_pos hj, mul_one]
        have := (g4 j).trans (hGK.1 j)
        linarith
      · rw [if_neg hj, mul_zero, zero_add]
        exact hGK.2 j (not_lt.1 hj)
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range n, L n j ω := Finset.sum_nonneg fun j _ => g1 n j
    have hcount : ∑ j ∈ Finset.range n, (if j < K then (1 : ℝ) else 0) ≤ K := by
      rw [Finset.sum_boole]
      have : (Finset.range n).filter (fun j => j < K) ⊆ Finset.range K := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
      have h2 := Finset.card_le_card this
      rw [Finset.card_range] at h2
      exact_mod_cast h2
    have hsum : ∑ j ∈ Finset.range n, L n j ω ≤ W ^ 2 * ((K : ℝ) * K + n * η) := by
      calc ∑ j ∈ Finset.range n, L n j ω
          ≤ ∑ j ∈ Finset.range n, W ^ 2 * ((K : ℝ) * (if j < K then 1 else 0) + η) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = W ^ 2 * ((K : ℝ) * ∑ j ∈ Finset.range n, (if j < K then (1 : ℝ) else 0) + n * η) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
        _ ≤ W ^ 2 * ((K : ℝ) * K + n * η) := by
            gcongr
    have havg : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, L n j ω < ε' := by
      have h1 : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, L n j ω ≤
          W ^ 2 * (K : ℝ) ^ 2 / n + W ^ 2 * η := by
        calc (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, L n j ω
            ≤ (n : ℝ)⁻¹ * (W ^ 2 * ((K : ℝ) * K + n * η)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = W ^ 2 * (K : ℝ) ^ 2 / n + W ^ 2 * η := by field_simp
      have h2 : W ^ 2 * η = ε' / 4 := by rw [hηdef]; field_simp
      linarith
    rw [abs_of_nonneg (mul_nonneg (by positivity) hsum0)] at hω
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc P.real {x | ε' ≤ dist ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, L n j x) 0}
      ≤ P.real ((G K)ᶜ ∪ Bd) := measureReal_mono hsub
    _ ≤ P.real (G K)ᶜ + P.real Bd := measureReal_union_le _ _
    _ < δ := by rw [hBdr]; linarith
end PJ_F6B
open PolyakJuditsky.Averaging PJ_F6B in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (hξ : LinearNoiseAssumptions P ℱ ξ S) (B : Matrix (Fin N) (Fin N) ℝ) :
    TendstoInDistribution
      (fun (t : ℕ) (ω : Ω) => (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply B (ξ j ω))
      atTop id (fun _ => P) (multivariateGaussian 0 (B * S * B.transpose)) := by
  have hξm : ∀ t, Measurable (ξ t) := fun t => (hξ.adapted t).mono (ℱ.le t) le_rfl
  have hBc : Continuous (matApply B) := by
    unfold matApply; exact (Matrix.toEuclideanLin B).continuous_of_finiteDimensional
  have hPSD : (B * S * B.transpose).PosSemidef := by
    have := hξ.posDef.posSemidef.mul_mul_conjTranspose_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine tendstoInDistribution_multivariateGaussian_of_inner P _ _ hPSD (fun n => ?_) (fun u => ?_)
  · have hm : Measurable fun ω => ∑ j ∈ Finset.Ico 1 n, matApply B (ξ j ω) :=
      Finset.measurable_fun_sum _ (fun j _ => hBc.measurable.comp (hξm j))
    exact (hm.const_smul ((Real.sqrt (n : ℝ))⁻¹)).aemeasurable
  · set v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun a => ∑ i, u i * B i a) with hvdef
    set d : ℕ → Ω → ℝ := fun j ω => inner ℝ v (ξ j ω) with hddef
    have hfun : (fun (n : ℕ) (ω : Ω) => inner ℝ u ((Real.sqrt n)⁻¹ •
        ∑ j ∈ Finset.Ico 1 n, matApply B (ξ j ω))) =
        fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.Ico 1 n, d j ω := by
      funext n ω
      rw [inner_smul_right, inner_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => inner_matApply B u (ξ j ω))
    have hσ : ∑ a, ∑ b, v a * v b * S a b = ∑ i, ∑ j, u i * (B * S * B.transpose) i j * u j := by
      rw [← quad_eq]
    have hσ0 : 0 ≤ ∑ a, ∑ b, v a * v b * S a b := by
      rw [hσ]
      have := hPSD.dotProduct_mulVec_nonneg (WithLp.ofLp u)
      rw [star_trivial] at this
      refine this.trans (le_of_eq ?_)
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    have hdL2 : ∀ t, MemLp (d t) 2 P := fun t => (innerSL ℝ v).comp_memLp' (hξ.memLp t)
    have hadapt : Adapted ℱ d := fun t =>
      (continuous_const.inner continuous_id).measurable.comp (hξ.adapted t)
    have hmds : ∀ j, P[d (j + 1) | ℱ j] =ᵐ[P] 0 := by
      intro j
      have h := condExp_bilin_of_stronglyMeasurable_left (m := ℱ j) (μ := P) (innerSL ℝ)
        (f := fun _ => v) (g := ξ (j + 1)) stronglyMeasurable_const
        ((hdL2 (j + 1)).integrable one_le_two) ((hξ.memLp (j + 1)).integrable one_le_two)
      filter_upwards [h, hξ.mds j] with ω e1 e2
      try simp only [innerSL_apply_apply] at e1
      refine e1.trans ?_
      rw [e2]
      simp
    have := martingale_clt_conditional P ℱ d hadapt hdL2 hmds _ hσ0 (var_part P ℱ ξ S hξ v)
      (fun ε hε => lind_part P ℱ ξ S hξ v ε hε)
    rw [hfun, ← hσ]
    exact this
