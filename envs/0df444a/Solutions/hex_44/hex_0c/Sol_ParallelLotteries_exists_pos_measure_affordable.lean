-- Prove2me | solution 1 for ParallelLotteries.exists_pos_measure_affordable
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:26:21.752851+00:00
-- url     : https://prove2.me/submissions/e95d6bf8-fa80-44e4-808e-2fcb5851f217

import Mathlib
import Definitions.hex_e6.hex_73.Def_ParallelLotteries_Model
import Definitions.hex_df.hex_d4.Def_ParallelLotteries_Budget

open MeasureTheory

namespace ParallelLotteries

lemma epma_chi_nonneg_le {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Strategy n k) (i : Fin n) :
    0 ≤ chi s p i ∧ chi s p i ≤ (s.tickets i : ℝ) * p i ∧ chi s p i ≤ 1 := by
  have h1 : ∀ j, 0 ≤ 1 - p j ∧ 1 - p j ≤ 1 := fun j => ⟨by linarith [(hp j).2], by linarith [(hp j).1]⟩
  have hprod0 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j => s.rank j < s.rank i),
      (1 - p j) ^ s.tickets j := Finset.prod_nonneg fun j _ => pow_nonneg (h1 j).1 _
  have hprod1 : ∏ j ∈ Finset.univ.filter (fun j => s.rank j < s.rank i),
      (1 - p j) ^ s.tickets j ≤ 1 :=
    Finset.prod_le_one (fun j _ => pow_nonneg (h1 j).1 _) fun j _ => pow_le_one₀ (h1 j).1 (h1 j).2
  have hpw0 : 0 ≤ (1 - p i) ^ s.tickets i := pow_nonneg (h1 i).1 _
  have hpw1 : (1 - p i) ^ s.tickets i ≤ 1 := pow_le_one₀ (h1 i).1 (h1 i).2
  have hbern : 1 + (s.tickets i : ℝ) * (-p i) ≤ (1 + -p i) ^ s.tickets i :=
    one_add_mul_le_pow (by linarith [(hp i).2]) _
  have hA0 : 0 ≤ 1 - (1 - p i) ^ s.tickets i := by linarith
  have hA : 1 - (1 - p i) ^ s.tickets i ≤ (s.tickets i : ℝ) * p i := by
    rw [← sub_eq_add_neg] at hbern; nlinarith
  unfold chi
  refine ⟨mul_nonneg hA0 hprod0, ?_, ?_⟩
  · calc _ ≤ (1 - (1 - p i) ^ s.tickets i) * 1 := mul_le_mul_of_nonneg_left hprod1 hA0
      _ ≤ _ := by linarith
  · calc _ ≤ (1 - (1 - p i) ^ s.tickets i) * 1 := mul_le_mul_of_nonneg_left hprod1 hA0
      _ ≤ 1 := by linarith

lemma epma_cost_le_one {n k : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Strategy n k) : cost k p (chi s p) ≤ 1 := by
  unfold cost
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), chi s p i / p i ≤ (k : ℝ) := by
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), (s.tickets i : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
          rw [div_le_iff₀ hpi]; exact (epma_chi_nonneg_le p hp s i).2.1
      _ ≤ ∑ i, (s.tickets i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ k := by
          have := s.2
          unfold Strategy.tickets
          exact_mod_cast this
  rw [one_div, inv_mul_le_iff₀ hkpos]; linarith

lemma epma_cost_integral {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (η : Measure (Fin n → ℝ))
    (x : (Fin n → ℝ) → Fin n → ℝ) (hx : ∀ i, Integrable (fun v => x v i) η) :
    ∫ v, cost k p (x v) ∂η =
      (1 / (k : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), (∫ v, x v i ∂η) / p i := by
  unfold cost
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hx i).div_const _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_div _ _

end ParallelLotteries

open ParallelLotteries in
theorem solution {n k : ℕ} (hk : 1 ≤ k) (μ : Fin n → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (M : ℝ) (hM : 0 < M) (η : Measure (Fin n → ℝ))
    [IsProbabilityMeasure η] (hη : η ≪ volume) (Φ : (Fin n → ℝ) → Strategy n k)
    (p : Fin n → ℝ) (heq : IsEquilibrium M μ η Φ p) (x' : (Fin n → ℝ) → Fin n → ℝ)
    (hx' : IsTradeReallocation M μ η (eqAllocation Φ p) x') :
    (∫ v, cost k p (eqAllocation Φ p v) ∂η = ∫ v, cost k p (x' v) ∂η) ∧
    0 < η {v | cost k p (x' v) ≤ cost k p (eqAllocation Φ p v) ∧
      cost k p (eqAllocation Φ p v) ≤ 1} := by
  obtain ⟨hp, hΦ, -, -⟩ := heq
  obtain ⟨⟨hx'm, hx'b, -, -⟩, htr⟩ := hx'
  have hxi : ∀ i, Integrable (fun v => eqAllocation Φ p v i) η := by
    intro i
    have hm : Measurable (fun v => eqAllocation Φ p v i) :=
      (Measurable.of_discrete (f := fun s : Strategy n k => chi s p i)).comp hΦ
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => ?_)
    have := epma_chi_nonneg_le p hp (Φ v) i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simp only [eqAllocation]; linarith, this.2.2⟩
  have hx'i : ∀ i, Integrable (fun v => x' v i) η := by
    intro i
    have hm : Measurable (fun v => x' v i) := (measurable_pi_apply i).comp hx'm
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hx'b v i).1], (hx'b v i).2⟩
  have h1 : ∫ v, cost k p (eqAllocation Φ p v) ∂η = ∫ v, cost k p (x' v) ∂η := by
    rw [epma_cost_integral k p η _ hxi, epma_cost_integral k p η _ hx'i]
    simp_rw [htr]
  refine ⟨h1, ?_⟩
  have hle : ∀ v, cost k p (eqAllocation Φ p v) ≤ 1 := fun v => epma_cost_le_one hk p hp (Φ v)
  have hset : {v | cost k p (x' v) ≤ cost k p (eqAllocation Φ p v) ∧
      cost k p (eqAllocation Φ p v) ≤ 1} =
      {v | cost k p (x' v) ≤ cost k p (eqAllocation Φ p v)} := by
    ext v; simp [hle v]
  rw [hset, pos_iff_ne_zero]
  intro h0
  have hae : ∀ᵐ v ∂η, cost k p (eqAllocation Φ p v) < cost k p (x' v) := by
    rw [ae_iff]; simpa using h0
  have hcint : ∀ (x : (Fin n → ℝ) → Fin n → ℝ), (∀ i, Integrable (fun v => x v i) η) →
      Integrable (fun v => cost k p (x v)) η := by
    intro x hx
    unfold cost
    exact (integrable_finsetSum _ fun i _ => (hx i).div_const _).const_mul _
  have hdi := (hcint _ hx'i).sub (hcint _ hxi)
  have hz : ∫ v, (cost k p (x' v) - cost k p (eqAllocation Φ p v)) ∂η = 0 := by
    rw [integral_sub (hcint _ hx'i) (hcint _ hxi)]; linarith
  have hnn : 0 ≤ᵐ[η] fun v => cost k p (x' v) - cost k p (eqAllocation Φ p v) :=
    hae.mono fun v hv => by simp only [Pi.zero_apply]; linarith
  have h0' := (integral_eq_zero_iff_of_nonneg_ae hnn hdi).mp hz
  have hfalse : ∀ᵐ v ∂η, False := (hae.and h0').mono fun v hv => by
    simp only [Pi.zero_apply] at hv; linarith [hv.1, hv.2]
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero η hfalse
