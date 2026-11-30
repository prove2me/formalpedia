-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_increment_comparison_slepian_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:06.903387+00:00
-- url     : https://prove2.me/submissions/15bff05b-f7ff-44ec-bf47-9f1343d41f9f

import Mathlib

open MeasureTheory ProbabilityTheory Real

namespace KPG7Aux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov (m : ℕ) (i j : Fin m) :
    ∫ v : Fin m → ℝ, v i * v j ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : Fin m → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : Fin m => gaussianReal 0 1)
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

lemma isometry (m : ℕ) (a : Fin m → ℝ) :
    ∫ v : Fin m → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      ∑ i, a i ^ 2 := by
  classical
  have hint : ∀ i j : Fin m, Integrable (fun v : Fin m → ℝ => a i * a j * (v i * v j))
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
    intro i j
    apply Integrable.const_mul
    have h2 : MemLp (fun v : Fin m → ℝ => v i) 2 (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun v : Fin m → ℝ => v j) 2 (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun v : Fin m → ℝ => (∑ i, a i * v i) ^ 2) =
      fun v => ∑ i, ∑ j, a i * a j * (v i * v j) := by
    funext v; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul, cov]
  simp [sq]

end KPG7Aux

open KPG7Aux

theorem solution :
    (∀ (m : ℕ) (a : Fin m → ℝ),
      ∫ v : Fin m → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
        ∑ i, a i ^ 2) ∧
    ∀ (n : ℕ), 0 < n → ∀ (L : ℝ) (ϕ : ℝ → ℝ), (∀ x y, |ϕ x - ϕ y| ≤ L * |x - y|) →
      (∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ 1) → ∀ (x y : Fin n → ℝ) (σ σ' : ℝ), (σ = 1 ∨ σ = -1) →
      (σ' = 1 ∨ σ' = -1) →
      ∫ v : Fin (n + 1) → ℝ,
          (σ / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * ϕ (x i) -
            σ' / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * ϕ (y i)) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) ≤
        ∫ v : Fin (n + 1) → ℝ,
          ((L / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * x i + σ * v (Fin.last n)) -
            (L / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * y i + σ' * v (Fin.last n))) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  refine ⟨isometry, ?_⟩
  intro n hn L ϕ hL h01 x y σ σ' hσ hσ'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set b₁ : Fin (n + 1) → ℝ := Fin.lastCases 0 (fun i => (σ * ϕ (x i) - σ' * ϕ (y i)) / Real.sqrt n)
  set b₂ : Fin (n + 1) → ℝ := Fin.lastCases (σ - σ') (fun i => L * (x i - y i) / Real.sqrt n)
  have e₁ : (fun v : Fin (n + 1) → ℝ =>
      (σ / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * ϕ (x i) -
        σ' / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * ϕ (y i)) ^ 2) =
      fun v => (∑ k, b₁ k * v k) ^ 2 := by
    funext v
    rw [Fin.sum_univ_castSucc]
    simp only [b₁, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have e₂ : (fun v : Fin (n + 1) → ℝ =>
      ((L / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * x i + σ * v (Fin.last n)) -
        (L / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * y i + σ' * v (Fin.last n))) ^ 2) =
      fun v => (∑ k, b₂ k * v k) ^ 2 := by
    funext v
    rw [Fin.sum_univ_castSucc]
    simp only [b₂, Fin.lastCases_last, Fin.lastCases_castSucc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    have : ∑ i : Fin n, L * (x i - y i) / Real.sqrt n * v (Fin.castSucc i) =
        ∑ i : Fin n, L / Real.sqrt n * (v (Fin.castSucc i) * x i) -
          ∑ i : Fin n, L / Real.sqrt n * (v (Fin.castSucc i) * y i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [this]; ring
  rw [e₁, e₂, isometry, isometry, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [b₁, b₂, Fin.lastCases_last, Fin.lastCases_castSucc]
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · -- σ = σ' = 1
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    apply Finset.sum_le_sum; intro i _
    rw [div_pow, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := hL (x i) (y i)
    have h0 : 0 ≤ |ϕ (x i) - ϕ (y i)| := abs_nonneg _
    have : (1 * ϕ (x i) - 1 * ϕ (y i)) ^ 2 = |ϕ (x i) - ϕ (y i)| ^ 2 := by rw [sq_abs]; ring
    rw [this, mul_pow, ← sq_abs (x i - y i)]
    calc |ϕ (x i) - ϕ (y i)| ^ 2 ≤ (L * |x i - y i|) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = L ^ 2 * |x i - y i| ^ 2 := by ring
  · -- σ = 1, σ' = -1
    have hb : ∑ i : Fin n, ((1 * ϕ (x i) - -1 * ϕ (y i)) / Real.sqrt n) ^ 2 ≤ 4 := by
      calc ∑ i : Fin n, ((1 * ϕ (x i) - -1 * ϕ (y i)) / Real.sqrt n) ^ 2
          ≤ ∑ _i : Fin n, 4 / (n : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            rw [div_pow, hsq]
            apply div_le_div_of_nonneg_right _ hn'.le
            have := h01 (x i); have := h01 (y i); nlinarith
        _ = 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have : 0 ≤ ∑ i : Fin n, (L * (x i - y i) / Real.sqrt n) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · -- σ = -1, σ' = 1
    have hb : ∑ i : Fin n, ((-1 * ϕ (x i) - 1 * ϕ (y i)) / Real.sqrt n) ^ 2 ≤ 4 := by
      calc ∑ i : Fin n, ((-1 * ϕ (x i) - 1 * ϕ (y i)) / Real.sqrt n) ^ 2
          ≤ ∑ _i : Fin n, 4 / (n : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            rw [div_pow, hsq]
            apply div_le_div_of_nonneg_right _ hn'.le
            have := h01 (x i); have := h01 (y i); nlinarith
        _ = 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have : 0 ≤ ∑ i : Fin n, (L * (x i - y i) / Real.sqrt n) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · -- σ = σ' = -1
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    apply Finset.sum_le_sum; intro i _
    rw [div_pow, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := hL (x i) (y i)
    have h0 : 0 ≤ |ϕ (x i) - ϕ (y i)| := abs_nonneg _
    have : (-1 * ϕ (x i) - -1 * ϕ (y i)) ^ 2 = |ϕ (x i) - ϕ (y i)| ^ 2 := by rw [sq_abs]; ring
    rw [this, mul_pow, ← sq_abs (x i - y i)]
    calc |ϕ (x i) - ϕ (y i)| ^ 2 ≤ (L * |x i - y i|) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = L ^ 2 * |x i - y i| ^ 2 := by ring
