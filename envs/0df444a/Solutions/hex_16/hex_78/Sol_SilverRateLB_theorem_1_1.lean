-- Prove2me | solution 1 for SilverRateLB.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:34:08.172166+00:00
-- url     : https://prove2.me/submissions/405aaf5c-1047-4eaa-9852-a267050118cf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_60.hex_a5.Thm_SilverRateLB_eq_19_fixed_eta
import Theorems.hex_83.hex_4b.Thm_SilverRateLB_eq_20_log_a
import Theorems.hex_c5.hex_28.Thm_SilverRateLB_footnote_6_rescaling

section
open scoped ENNReal

namespace SilverRateLB.Dev.T11
open SilverRateLB

lemma pSil_nonneg : 0 ≤ pSil := by
  unfold pSil
  apply Real.logb_nonneg (by norm_num)
  have := Real.sqrt_nonneg 2
  linarith

lemma pSil_le : pSil ≤ 3 / 2 := by
  unfold pSil
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have h : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h]
  have : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    simpa using this
  linarith

lemma aOf_pos (ε γ : ℝ) : 2 ≤ aOf ε γ := le_max_left _ _

lemma key (C0 : ℝ) (hC0 : 0 < C0)
    (h20 : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 →
      Real.log (aOf ((η / 16) ^ (pSil + η)) (η / 4)) ≤ C0 * η⁻¹ * Real.log (1 / η))
    (ℓ l η : ℝ) (hℓ : 40000 ≤ ℓ) (hl : l = Real.log ℓ) (hη : η = Real.sqrt (l / ℓ)) :
    0 < η ∧ η ≤ 1 / 10 ∧ 1 ≤ η * ℓ ∧
    Real.log (2 ^ (2 * (pSil + η) + 1) * aOf ((η / 16) ^ (pSil + η)) (η / 4)) ≤
      (C0 / 2 + 5) * (η * ℓ) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hl1 : 1 ≤ l := by
    rw [hl]
    have h1 : Real.log 40000 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hℓ
    have h2 : (1 : ℝ) ≤ Real.log 40000 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hs : 200 ≤ Real.sqrt ℓ := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
  have hl2 : l ≤ 2 * Real.sqrt ℓ := by
    rw [hl]
    have hsp : 0 < Real.sqrt ℓ := by linarith
    have := Real.log_le_sub_one_of_pos hsp
    have h3 : Real.log ℓ = 2 * Real.log (Real.sqrt ℓ) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_mul hsp.ne' hsp.ne']; ring
    linarith
  have hlpos : 0 < l := by linarith
  have hq : 0 < l / ℓ := div_pos hlpos hℓ0
  have hηpos : 0 < η := by rw [hη]; exact Real.sqrt_pos.mpr hq
  have hη2 : η ^ 2 = l / ℓ := by rw [hη]; exact Real.sq_sqrt hq.le
  have hηl : η ^ 2 * ℓ = l := by rw [hη2]; field_simp
  have hη10 : η ≤ 1 / 10 := by
    rw [hη, Real.sqrt_le_left (by norm_num)]
    rw [div_le_iff₀ hℓ0]
    nlinarith
  have hηℓ : 1 ≤ η * ℓ := by
    by_contra hcon
    push_neg at hcon
    have : (η * ℓ) ^ 2 < 1 := by
      have h0 : 0 ≤ η * ℓ := by positivity
      nlinarith
    have : (η * ℓ) ^ 2 = l * ℓ := by rw [mul_pow, ← hηl]; ring
    nlinarith
  refine ⟨hηpos, hη10, hηℓ, ?_⟩
  have ha := h20 η hηpos hη10
  have hapos : 0 < aOf ((η / 16) ^ (pSil + η)) (η / 4) := by
    have := aOf_pos ((η / 16) ^ (pSil + η)) (η / 4); linarith
  rw [Real.log_mul (by positivity) hapos.ne', Real.log_rpow (by norm_num)]
  -- log(1/η) ≤ l/2
  have hlogη : Real.log (1 / η) ≤ l / 2 := by
    have h1 : Real.log (η ^ 2) = Real.log (l / ℓ) := by rw [hη2]
    rw [Real.log_pow, Real.log_div hlpos.ne' hℓ0.ne', ← hl] at h1
    have h2 : 0 ≤ Real.log l := Real.log_nonneg hl1
    rw [one_div, Real.log_inv]
    push_cast at h1
    linarith
  have hb : C0 * η⁻¹ * Real.log (1 / η) ≤ C0 / 2 * (η * ℓ) := by
    have : η⁻¹ * Real.log (1 / η) ≤ η⁻¹ * (l / 2) :=
      mul_le_mul_of_nonneg_left hlogη (by positivity)
    have h2 : η⁻¹ * (l / 2) = η * ℓ / 2 := by
      rw [← hηl]; field_simp
    calc C0 * η⁻¹ * Real.log (1 / η) = C0 * (η⁻¹ * Real.log (1 / η)) := by ring
      _ ≤ C0 * (η⁻¹ * (l / 2)) := mul_le_mul_of_nonneg_left this hC0.le
      _ = C0 / 2 * (η * ℓ) := by rw [h2]; ring
  have hq2 : (2 * (pSil + η) + 1) * Real.log 2 ≤ 5 := by
    have := pSil_le
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 2 * (pSil + η) + 1 ≤ 5 := by linarith
    have h5 : 0 ≤ 2 * (pSil + η) + 1 := by have := pSil_nonneg; linarith
    nlinarith
  nlinarith

theorem chk_theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ L : ℝ, 0 < L → ∀ H : List ℝ, (∀ h ∈ H, 0 ≤ h) →
      N ≤ H.length →
      ENNReal.ofReal ((H.length : ℝ) ^ (-(pSil + C * Real.sqrt
          (Real.log (Real.log H.length) / Real.log H.length)))) ≤ worstCaseRate L H := by
  obtain ⟨C0, hC0, h20⟩ := eq_20_log_a
  refine ⟨C0 / 2 + 6, by positivity, ⌈Real.exp 40000⌉₊, ?_⟩
  intro L hL H hH hN
  have hn : Real.exp 40000 ≤ (H.length : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hnpos : (0 : ℝ) < H.length := lt_of_lt_of_le (Real.exp_pos _) hn
  have hℓ : (40000 : ℝ) ≤ Real.log H.length := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  obtain ⟨hη0, hη10, -, hlog⟩ := key C0 hC0 h20 (Real.log H.length)
    (Real.log (Real.log H.length))
    (Real.sqrt (Real.log (Real.log H.length) / Real.log H.length)) hℓ rfl rfl
  set η := Real.sqrt (Real.log (Real.log H.length) / Real.log H.length) with hηdef
  set ℓ := Real.log (H.length : ℝ) with hℓdef
  rw [footnote_6_rescaling L hL H]
  refine le_trans ?_ (eq_19_fixed_eta η hη0 hη10 H.length (by exact_mod_cast
    (show 1 ≤ H.length by
      have : (1 : ℝ) ≤ H.length := by linarith [Real.add_one_le_exp (40000 : ℝ)]
      exact_mod_cast this)) (H.map (fun h => L * h)) (by simp) (by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    exact mul_nonneg hL.le (hH x hx)))
  apply ENNReal.ofReal_le_ofReal
  set A := (2 : ℝ) ^ (2 * (pSil + η) + 1) * aOf ((η / 16) ^ (pSil + η)) (η / 4) with hA
  have hApos : 0 < A := by
    have := aOf_pos ((η / 16) ^ (pSil + η)) (η / 4)
    have : 0 < aOf ((η / 16) ^ (pSil + η)) (η / 4) := by linarith
    positivity
  have e1 : (H.length : ℝ) ^ (-(pSil + (C0 / 2 + 6) * η)) = Real.exp (-(pSil + (C0 / 2 + 6) * η) * ℓ) := by
    rw [Real.rpow_def_of_pos hnpos, hℓdef]; ring_nf
  have e2 : (H.length : ℝ) ^ (-(pSil + η)) = Real.exp (-(pSil + η) * ℓ) := by
    rw [Real.rpow_def_of_pos hnpos, hℓdef]; ring_nf
  have e3 : 1 / A = Real.exp (-Real.log A) := by
    rw [Real.exp_neg, Real.exp_log hApos]; simp
  rw [e1, e2, e3, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [hlog]

end SilverRateLB.Dev.T11
end
theorem solution : type_of% @SilverRateLB.Dev.T11.chk_theorem_1_1 := @SilverRateLB.Dev.T11.chk_theorem_1_1
