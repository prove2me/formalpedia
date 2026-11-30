-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_khintchine_kahane_unit_constant_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:37.37863+00:00
-- url     : https://prove2.me/submissions/303e4815-62dc-4de9-a185-b7d52f15784d

import Mathlib

open MeasureTheory ProbabilityTheory Finset

namespace GKKAux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ v : ι → ℝ, v i * v j ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : ι → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : ι => gaussianReal 0 1)
  rw [e, hp]
  split_ifs with hij
  · subst hij
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · subst hk; simp only [if_true]; exact second_moment
    · simp [hk]
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hji : ¬ i = j := hij
    simp only [if_true, hji, if_false, mul_one]
    exact integral_id_gaussianReal


lemma coord_memLp {n : ℕ} (i : Fin n) (r : NNReal) :
    MemLp (fun g : Fin n → ℝ => g i) r (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
  (memLp_id_gaussianReal r).comp_measurePreserving (measurePreserving_eval _ i)

lemma S_memLp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (v : Fin n → H)
    (r : NNReal) :
    MemLp (fun g : Fin n → ℝ => ∑ i, g i • v i) r (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have e : (fun g : Fin n → ℝ => ∑ i, g i • v i) =
      ∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ (v i)) ∘ fun g : Fin n → ℝ => g i) := by
    funext g; simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [e]
  exact memLp_finsetSum' _ fun i _ =>
    ContinuousLinearMap.comp_memLp' _ (coord_memLp i r)

lemma second {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (v : Fin n → H) :
    ∫ g, ‖∑ i, g i • v i‖ ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = ∑ i, ‖v i‖ ^ 2 := by
  have hint : ∀ i j : Fin n, Integrable (fun g : Fin n → ℝ => (g i * g j) * inner ℝ (v i) (v j))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro i j
    apply Integrable.mul_const
    have h2 : MemLp (fun g : Fin n → ℝ => g i) 2 (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun g : Fin n → ℝ => g j) 2 (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun g : Fin n → ℝ => ‖∑ i, g i • v i‖ ^ 2) =
      fun g => ∑ i, ∑ j, (g i * g j) * inner ℝ (v i) (v j) := by
    funext g
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_mul_const, cov, ite_mul, zero_mul, one_mul]
  rw [sum_ite_eq univ i, if_pos (mem_univ _), real_inner_self_eq_norm_sq]

end GKKAux

open GKKAux

theorem solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (v : Fin n → H) (p : ℝ) (hp : 1 ≤ p) :
    let M : ℝ := (∫ g, ‖∑ i, g i • v i‖ ^ p ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ (1 / p)
    (p ≤ 2 → M ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)) ∧ (2 ≤ p → Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ M) := by
  intro M
  simp only [M]
  set μ := Measure.pi fun _ : Fin n => gaussianReal 0 1 with hμ
  have hp0 : 0 < p := by linarith
  set X : (Fin n → ℝ) → ℝ := fun g => ‖∑ i, g i • v i‖ with hX
  have hX0 : ∀ g, 0 ≤ X g := fun g => norm_nonneg _
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun g => X g ^ r) μ := by
    intro r hr
    have h := (S_memLp v r.toNNReal).integrable_norm_rpow (by simpa using hr) (by simp)
    simpa [Real.coe_toNNReal _ hr.le] using h
  have hsec : ∫ g, X g ^ (2 : ℝ) ∂μ = ∑ i, ‖v i‖ ^ 2 := by
    simp only [X, Real.rpow_two]; exact second v
  have hS0 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hae : ∀ r : ℝ, ∀ᵐ g ∂μ, X g ^ r ∈ Set.Ici (0 : ℝ) :=
    fun r => Filter.Eventually.of_forall fun g => Real.rpow_nonneg (hX0 g) r
  refine ⟨fun hp2 => ?_, fun hp2 => ?_⟩
  · -- concavity of t ↦ t^(p/2)
    have hJ := (Real.concaveOn_rpow (p := p / 2) (by positivity) (by linarith)).le_map_integral
      (μ := μ) (f := fun g => X g ^ (2 : ℝ))
      ((Real.continuous_rpow_const (by positivity)).continuousOn) isClosed_Ici (hae 2) (hint 2 (by norm_num))
      (by
        have e : ((fun x : ℝ => x ^ (p / 2)) ∘ fun g => X g ^ (2 : ℝ)) = fun g => X g ^ p := by
          funext g; simp only [Function.comp]; rw [← Real.rpow_mul (hX0 g)]; congr 1; ring
        rw [e]; exact hint p hp0)
    have e : ∀ g, (X g ^ (2 : ℝ)) ^ (p / 2) = X g ^ p := fun g => by
      rw [← Real.rpow_mul (hX0 g)]; congr 1; ring
    simp only [e, hsec] at hJ
    have hA0 : 0 ≤ ∫ g, X g ^ p ∂μ := integral_nonneg fun g => Real.rpow_nonneg (hX0 g) _
    rw [Real.sqrt_eq_rpow]
    calc (∫ g, X g ^ p ∂μ) ^ (1 / p) ≤ ((∑ i, ‖v i‖ ^ 2) ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow hA0 hJ (by positivity)
      _ = (∑ i, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hS0]; congr 1; field_simp
  · have hr : 1 ≤ p / 2 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hJ := (convexOn_rpow hr).map_integral_le
      (μ := μ) (f := fun g => X g ^ (2 : ℝ))
      ((Real.continuous_rpow_const (by positivity)).continuousOn) isClosed_Ici (hae 2) (hint 2 (by norm_num))
      (by
        have e : ((fun x : ℝ => x ^ (p / 2)) ∘ fun g => X g ^ (2 : ℝ)) = fun g => X g ^ p := by
          funext g; simp only [Function.comp]; rw [← Real.rpow_mul (hX0 g)]; congr 1; ring
        rw [e]; exact hint p hp0)
    have e : ∀ g, (X g ^ (2 : ℝ)) ^ (p / 2) = X g ^ p := fun g => by
      rw [← Real.rpow_mul (hX0 g)]; congr 1; ring
    simp only [e, hsec] at hJ
    rw [Real.sqrt_eq_rpow]
    calc (∑ i, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) = ((∑ i, ‖v i‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
          rw [← Real.rpow_mul hS0]; congr 1; field_simp
      _ ≤ (∫ g, X g ^ p ∂μ) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hJ (by positivity)
