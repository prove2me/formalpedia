-- Prove2me | solution 1 for BiasVarianceMinimax.reduction_60_74
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:12:47.447439+00:00
-- url     : https://prove2.me/submissions/7df1412d-aea1-42f4-baa3-35a5db77212f

import Mathlib
import Definitions.hex_bc.hex_28.Def_BiasVarianceMinimax_IsOptimal
import Definitions.hex_bb.hex_7a.Def_BiasVarianceMinimax_weightStar

open BiasVarianceMinimax

namespace BVM67

/-- Weighted least-norm problem with two linear constraints, in closed form. -/
theorem alg {n : ℕ} (r m σ v : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hσr : ∀ i, σ i * r i = 1)
    (A B C D a : ℝ) (hA : A = ∑ i, r i * m i ^ 2) (hB : B = ∑ i, r i * m i) (hC : C = ∑ i, r i)
    (hD : D = A * C - B ^ 2) (hD0 : D ≠ 0) (l₁ l₂ : ℝ) (hl₁ : l₁ = (C * a - B) / D)
    (hl₂ : l₂ = (A - B * a) / D) (w : Fin n → ℝ) (hw : ∀ i, w i = r i * (l₁ * m i + l₂)) :
    ∑ i, w i * m i = a ∧ ∑ i, w i = 1 ∧ ∑ i, σ i * w i ^ 2 = (C * a ^ 2 - 2 * B * a + A) / D ∧
      (∑ i, v i * m i = a → ∑ i, v i = 1 → ∑ i, σ i * w i ^ 2 ≤ ∑ i, σ i * v i ^ 2) := by
  have hw1 : ∑ i, w i * m i = l₁ * A + l₂ * B := by
    simp only [hw, hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw2 : ∑ i, w i = l₁ * B + l₂ * C := by
    simp only [hw, hB, hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmu : ∑ i, w i * m i = a := by
    rw [hw1]; rw [hl₁, hl₂]; field_simp; rw [hD]; ring
  have hsum : ∑ i, w i = 1 := by
    rw [hw2]; rw [hl₁, hl₂]; field_simp; rw [hD]; ring
  have hσw : ∀ i, σ i * w i = l₁ * m i + l₂ := fun i => by
    rw [hw, ← mul_assoc, hσr, one_mul]
  have hinner : ∀ u : Fin n → ℝ, ∑ i, σ i * w i * u i = l₁ * ∑ i, u i * m i + l₂ * ∑ i, u i := by
    intro u
    simp only [hσw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hval : ∑ i, σ i * w i ^ 2 = l₁ * a + l₂ := by
    have := hinner w
    rw [hmu, hsum, mul_one] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hmu, hsum, ?_, ?_⟩
  · rw [hval, hl₁, hl₂]; field_simp; ring
  · intro hv1 hv2
    have hv := hinner v
    rw [hv1, hv2, mul_one, ← hval] at hv
    have key : ∑ i, σ i * v i ^ 2 - ∑ i, σ i * w i ^ 2 = ∑ i, σ i * (v i - w i) ^ 2 := by
      have e : ∑ i, σ i * (v i - w i) ^ 2
          = ∑ i, σ i * v i ^ 2 - 2 * ∑ i, σ i * w i * v i + ∑ i, σ i * w i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hv]; ring
    have : 0 ≤ ∑ i, σ i * (v i - w i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hσ i) (sq_nonneg _)
    linarith

/-- Lagrange identity for a positive weighted variance. -/
theorem det_pos {n : ℕ} (hn : 2 ≤ n) (r m : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hm : m ⟨0, by omega⟩ ≠ m ⟨1, by omega⟩) :
    0 < (∑ i, r i * m i ^ 2) * (∑ i, r i) - (∑ i, r i * m i) ^ 2 := by
  have e : 2 * ((∑ i, r i * m i ^ 2) * (∑ i, r i) - (∑ i, r i * m i) ^ 2)
      = ∑ i, ∑ j, r i * r j * (m i - m j) ^ 2 := by
    have h1 : ∑ i, ∑ j, r i * r j * (m i - m j) ^ 2
        = ∑ i, ∑ j, (r i * m i ^ 2 * r j + r j * m j ^ 2 * r i - 2 * (r i * m i * (r j * m j))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hf : ∀ i j, 0 ≤ r i * r j * (m i - m j) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hr i).le (hr j).le) (sq_nonneg _)
  have h01 : 0 < r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * (m ⟨0, by omega⟩ - m ⟨1, by omega⟩) ^ 2 :=
    mul_pos (mul_pos (hr _) (hr _)) (by positivity [sub_ne_zero.mpr hm])
  have h1 : r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * (m ⟨0, by omega⟩ - m ⟨1, by omega⟩) ^ 2
      ≤ ∑ j, r ⟨0, by omega⟩ * r j * (m ⟨0, by omega⟩ - m j) ^ 2 :=
    Finset.single_le_sum (f := fun j => r ⟨0, by omega⟩ * r j * (m ⟨0, by omega⟩ - m j) ^ 2)
      (fun j _ => hf _ j) (Finset.mem_univ _)
  have h2 : ∑ j, r ⟨0, by omega⟩ * r j * (m ⟨0, by omega⟩ - m j) ^ 2
      ≤ ∑ i, ∑ j, r i * r j * (m i - m j) ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j, r i * r j * (m i - m j) ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ _)
  linarith

theorem closed_form_67 (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (n₀ n : ℕ) (hn : 2 ≤ n) (a : ℝ) :
    muSum q₁ q₂ n₀ n (twoDecay q₁ q₂ n₀ n a) = a ∧
    ∑ j, twoDecay q₁ q₂ n₀ n a j = 1 ∧
    (∀ v : Fin n → ℝ, muSum q₁ q₂ n₀ n v = a → ∑ j, v j = 1 →
      sigmaSum q₁ q₂ n₀ n (twoDecay q₁ q₂ n₀ n a) ≤ sigmaSum q₁ q₂ n₀ n v) ∧
    sigmaSum q₁ q₂ n₀ n (twoDecay q₁ q₂ n₀ n a) = quadForm q₁ q₂ n₀ n a := by
  set t : Fin n → ℝ := fun i => runPoint n₀ i with ht_def
  have ht : ∀ i, 0 < t i := fun i => by simp only [ht_def, runPoint]; positivity
  set k₁ := kappaOne q₁ q₂
  set k₂ := kappaTwo q₁ q₂
  set p := alpha q₁ q₂ * q₁
  have hs : 2 * alpha q₁ q₂ * q₂ = k₂ := by
    simp only [k₂, alpha, kappaTwo]; field_simp
  have hp1 : (1 : ℝ) = k₂ + p + p := by
    simp only [k₂, p, alpha, kappaTwo]; field_simp; ring
  have hpk : k₁ = k₂ + p := by
    simp only [k₁, k₂, p, alpha, kappaTwo, kappaOne]; field_simp; ring
  set r : Fin n → ℝ := fun i => 1 / t i ^ k₂
  set m : Fin n → ℝ := fun i => 1 / t i ^ p
  set σ : Fin n → ℝ := fun i => t i ^ k₂
  set A := phi n₀ n 1
  set B := phi n₀ n k₁
  set C := phi n₀ n k₂
  have hA : A = ∑ i, r i * m i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ht i
    have e : t i ^ (1 : ℝ) = t i ^ k₂ * (t i ^ p) ^ 2 := by
      rw [sq, ← mul_assoc, ← Real.rpow_add this, ← Real.rpow_add this, ← hp1]
    simp only [r, m, t] at e ⊢
    rw [e]; field_simp
  have hB : B = ∑ i, r i * m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ht i
    simp only [r, m]
    rw [hpk, Real.rpow_add this]
    simp only [t]; field_simp
  have hC : C = ∑ i, r i := rfl
  have hr : ∀ i, 0 < r i := fun i => by have := ht i; simp only [r]; positivity
  have hσ : ∀ i, 0 ≤ σ i := fun i => by have := ht i; simp only [σ]; positivity
  have hσr : ∀ i, σ i * r i = 1 := fun i => by
    have := ht i; simp only [σ, r]; field_simp
  have hm : m ⟨0, by omega⟩ ≠ m ⟨1, by omega⟩ := by
    have hp : 0 < p := by simp only [p, alpha]; positivity
    have h0 := ht ⟨0, by omega⟩
    have hlt : t ⟨0, by omega⟩ ^ p < t ⟨1, by omega⟩ ^ p :=
      Real.rpow_lt_rpow h0.le (by simp [t, runPoint]) hp
    simp only [m]
    intro h
    rw [div_eq_div_iff (Real.rpow_pos_of_pos h0 p).ne'
      (Real.rpow_pos_of_pos (ht ⟨1, by omega⟩) p).ne'] at h
    linarith
  set D := A * C - B ^ 2 with hD
  have hDpos : 0 < D := by
    rw [hD, hA, hB, hC]; exact det_pos hn r m hr hm
  have hxi : xi q₁ q₂ n₀ n = D⁻¹ • !![C, -B; -B, A] := by
    rw [xi, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv']
    congr 1
    simp only [D]; ring
  have hl : ∀ i, twoDecay q₁ q₂ n₀ n a i
      = r i * ((C * a - B) / D * m i + (A - B * a) / D) := by
    intro i
    have := ht i
    simp only [twoDecay, hxi, r, m]
    rw [show kappaOne q₁ q₂ = kappaTwo q₁ q₂ + p from hpk, Real.rpow_add this]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [t]
    field_simp
    ring
  have hmuS : ∀ v : Fin n → ℝ, muSum q₁ q₂ n₀ n v = ∑ i, v i * m i := fun v =>
    Finset.sum_congr rfl fun i _ => by simp only [m, t]; ring
  have hsigS : ∀ v : Fin n → ℝ, sigmaSum q₁ q₂ n₀ n v = ∑ i, σ i * v i ^ 2 := fun v =>
    Finset.sum_congr rfl fun i _ => by simp only [σ, t, hs]
  have hq : quadForm q₁ q₂ n₀ n a = (C * a ^ 2 - 2 * B * a + A) / D := by
    simp only [quadForm, hxi]
    simp [Matrix.smul_apply]
    field_simp
    ring
  have key := fun v => alg r m σ v hσ hσr A B C D a hA hB hC hD hDpos.ne' _ _ rfl rfl _ hl
  obtain ⟨h1, h2, h3, -⟩ := key 0
  refine ⟨by rw [hmuS]; exact h1, h2, ?_, by rw [hsigS, hq]; exact h3⟩
  intro v hv1 hv2
  rw [hsigS, hsigS]
  exact (key v).2.2.2 (by rw [← hmuS]; exact hv1) hv2

end BVM67

namespace BVM6074

theorem sigma_pos {q₁ q₂ : ℝ} {n₀ n : ℕ} (w : Fin n → ℝ) (hw : ∑ i, w i = 1) :
    0 < sigmaSum q₁ q₂ n₀ n w := by
  have ht : ∀ i : Fin n, 0 < runPoint n₀ i := fun i => by simp only [runPoint]; positivity
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ runPoint n₀ i ^ (2 * alpha q₁ q₂ * q₂) * w i ^ 2 :=
    fun i _ => mul_nonneg (Real.rpow_pos_of_pos (ht i) _).le (sq_nonneg _)
  rcases (Finset.sum_nonneg hf).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp h.symm
    have : ∀ i, w i = 0 := fun i => by
      have := h0 i (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (Real.rpow_pos_of_pos (ht i) _).ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    simp [this] at hw

theorem log_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Real.log x = Real.log y) : x = y :=
  Real.log_injOn_pos hx hy h

end BVM6074

theorem solution (q₁ q₂ K : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hK : 0 < K) (n₀ n : ℕ)
    (hn : 2 ≤ n) (a : ℝ) (ha : IsOptimal q₁ q₂ K n₀ n a) :
    IsLeast {S : ℝ | ∃ (w : Fin n → ℝ) (η : ℝ), Feasible60 q₁ q₂ K n₀ n w η S}
      (objective24 q₁ q₂ n₀ n a) ∧
    Feasible60 q₁ q₂ K n₀ n (twoDecay q₁ q₂ n₀ n a) (etaStar q₁ q₂ n₀ n a)
      (objective24 q₁ q₂ n₀ n a) := by
  have hp : 0 < q₁ + q₂ := by linarith
  have CF := fun b => BVM67.closed_form_67 q₁ q₂ hq₁ hq₂ n₀ n hn b
  have hQpos : ∀ b, 0 < quadForm q₁ q₂ n₀ n b := fun b => by
    rw [← (CF b).2.2.2]; exact BVM6074.sigma_pos _ (CF b).2.1
  have hF24 : ∀ b, Feasible24 q₁ q₂ K n₀ n b ↔
      quadForm q₁ q₂ n₀ n b ≤ K ^ (2 * (q₁ + q₂)) * b ^ 2 := fun b => by
    unfold Feasible24 quadForm
    constructor <;> intro h <;> nlinarith
  obtain ⟨hfa, hmin⟩ := ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := (hF24 0).mp hfa
    have := hQpos 0
    simp at *
    linarith
  have hatt : Feasible60 q₁ q₂ K n₀ n (twoDecay q₁ q₂ n₀ n a) (etaStar q₁ q₂ n₀ n a)
      (objective24 q₁ q₂ n₀ n a) := by
    have hμ := (CF a).1
    have hσ := (CF a).2.2.2
    have hQ := hQpos a
    have hfa' := (hF24 a).mp hfa
    have habs : 0 < |a| := abs_pos.mpr ha0
    have ha2 : 0 < a ^ 2 := by positivity
    unfold etaStar Feasible60
    rw [hμ, hσ]
    set Q := quadForm q₁ q₂ n₀ n a
    have hx : 0 < Q / a ^ 2 := div_pos hQ ha2
    have hη : 0 < (Q / a ^ 2) ^ (1 / (2 * (q₁ + q₂))) := Real.rpow_pos_of_pos hx _
    have hobj : 0 < objective24 q₁ q₂ n₀ n a := by
      unfold objective24; positivity
    have hlogx : Real.log (Q / a ^ 2) = Real.log Q - 2 * Real.log |a| := by
      rw [Real.log_div hQ.ne' ha2.ne', ← sq_abs, Real.log_pow]; push_cast; ring
    have hlobj : Real.log (objective24 q₁ q₂ n₀ n a)
        = 2 * q₂ / (q₁ + q₂) * Real.log |a| + q₁ / (q₁ + q₂) * Real.log Q := by
      unfold objective24
      rw [Real.log_mul (Real.rpow_pos_of_pos habs _).ne' (Real.rpow_pos_of_pos hQ _).ne',
        Real.log_rpow habs, Real.log_rpow hQ]
    refine ⟨hη, ?_, ?_, ?_, (CF a).2.1⟩
    · apply BVM6074.log_inj hobj (by positivity)
      rw [hlobj, ← sq_abs, abs_mul, mul_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, abs_of_pos (Real.rpow_pos_of_pos hη _),
        Real.log_rpow hη, Real.log_rpow hx, hlogx]
      field_simp
      ring
    · apply BVM6074.log_inj hobj (by positivity)
      rw [hlobj, Real.log_mul (by positivity) hQ.ne', one_div, Real.log_inv,
        Real.log_rpow hη, Real.log_rpow hx, hlogx]
      field_simp
      ring
    · have hxK : Q / a ^ 2 ≤ K ^ (2 * (q₁ + q₂)) := (div_le_iff₀ ha2).mpr hfa'
      calc (Q / a ^ 2) ^ (1 / (2 * (q₁ + q₂)))
          ≤ (K ^ (2 * (q₁ + q₂))) ^ (1 / (2 * (q₁ + q₂))) :=
            Real.rpow_le_rpow hx.le hxK (by positivity)
        _ = K := by rw [one_div, Real.rpow_rpow_inv hK.le (by positivity)]
  refine ⟨⟨⟨_, _, hatt⟩, ?_⟩, hatt⟩
  rintro S ⟨w, η, hη, hS1, hS2, hηK, hw⟩
  set μ := muSum q₁ q₂ n₀ n w
  set σ := sigmaSum q₁ q₂ n₀ n w
  have hσpos : 0 < σ := BVM6074.sigma_pos w hw
  have hηp : 0 < η ^ (2 * q₂) := Real.rpow_pos_of_pos hη _
  have hSσ : σ = η ^ (2 * q₂) * S := by rw [hS2]; field_simp
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, mul_zero, sq, mul_zero] at hS1
    rw [hS1, mul_zero] at hSσ
    linarith
  have habs : 0 < |μ| := abs_pos.mpr hμ0
  have hSpos : 0 < S := by rw [hS1]; have := Real.rpow_pos_of_pos hη q₁; positivity
  have hlogS : Real.log S = 2 * q₁ * Real.log η + 2 * Real.log |μ| := by
    rw [hS1, ← sq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη _), mul_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hη]
    push_cast; ring
  have hlogσ : Real.log σ = 2 * q₂ * Real.log η + Real.log S := by
    rw [hSσ, Real.log_mul hηp.ne' hSpos.ne', Real.log_rpow hη]
  have hQle : quadForm q₁ q₂ n₀ n μ ≤ σ := by
    rw [← (CF μ).2.2.2]; exact (CF μ).2.2.1 w rfl hw
  have hσK : σ ≤ K ^ (2 * (q₁ + q₂)) * μ ^ 2 := by
    have e : σ = η ^ (2 * (q₁ + q₂)) * |μ| ^ 2 := by
      apply BVM6074.log_inj hσpos (by positivity)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hη, Real.log_pow, hlogσ,
        hlogS]
      push_cast; ring
    rw [e, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hη.le hηK (by positivity)) (sq_nonneg _)
  have hfμ : Feasible24 q₁ q₂ K n₀ n μ := (hF24 μ).mpr (hQle.trans hσK)
  calc objective24 q₁ q₂ n₀ n a ≤ objective24 q₁ q₂ n₀ n μ := hmin μ hfμ
    _ ≤ |μ| ^ (2 * q₂ / (q₁ + q₂)) * σ ^ (q₁ / (q₁ + q₂)) := by
        unfold objective24
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hQpos μ).le hQle (by positivity)) (by positivity)
    _ = S := by
        apply BVM6074.log_inj (by positivity) hSpos
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow habs,
          Real.log_rpow hσpos, hlogσ, hlogS]
        field_simp
        ring
