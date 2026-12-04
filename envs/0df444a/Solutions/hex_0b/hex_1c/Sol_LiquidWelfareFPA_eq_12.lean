-- Prove2me | solution 1 for LiquidWelfareFPA.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:33:00.841574+00:00
-- url     : https://prove2.me/submissions/7eaed120-7e5c-4156-95cc-aa29780d9af9

import Mathlib
import Definitions.hex_0e.hex_af.Def_LiquidWelfareFPA_lam2
import Definitions.hex_2c.hex_22.Def_LiquidWelfareFPA_gamma0

open LiquidWelfareFPA

/-- `f(λ) = −γ ln(1−λ) − λ − 1` is strictly increasing on `(1−γ, 1)`. -/
lemma eq12_f_strict (γ a b : ℝ) (ha : 1 - γ < a) (hab : a < b) (hb : b < 1) :
    -γ * Real.log (1 - a) - a - 1 < -γ * Real.log (1 - b) - b - 1 := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - a := by linarith
  have hγ : 0 < γ := by linarith
  have hlog : 1 - (1 - b) / (1 - a) ≤ Real.log ((1 - a) / (1 - b)) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rwa [inv_div] at this
  rw [Real.log_div h2.ne' h1.ne'] at hlog
  have key : 1 - (1 - b) / (1 - a) = (b - a) / (1 - a) := by field_simp; ring
  rw [key] at hlog
  have : b - a < γ * ((b - a) / (1 - a)) := by
    rw [mul_div_assoc', lt_div_iff₀ h2]
    nlinarith
  nlinarith

lemma eq12_f_mono (γ a b : ℝ) (ha : 1 - γ ≤ a) (hab : a ≤ b) (hb : b < 1) :
    -γ * Real.log (1 - a) - a - 1 ≤ -γ * Real.log (1 - b) - b - 1 := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - a := by linarith
  have hlog : 1 - (1 - b) / (1 - a) ≤ Real.log ((1 - a) / (1 - b)) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rwa [inv_div] at this
  rw [Real.log_div h2.ne' h1.ne'] at hlog
  have key : 1 - (1 - b) / (1 - a) = (b - a) / (1 - a) := by field_simp; ring
  rw [key] at hlog
  have hγ : 0 ≤ γ := by linarith
  have : b - a ≤ γ * ((b - a) / (1 - a)) := by
    rw [mul_div_assoc', le_div_iff₀ h2]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlog hγ]

/-- Facts about `λ₂` for `γ ≥ 1`. -/
lemma eq12_lam2 (γ : ℝ) (hγ : 1 ≤ γ) :
    1 - γ ≤ lam2 γ ∧ lam2 γ < 1 ∧
      -γ * Real.log (1 - lam2 γ) - lam2 γ - 1 = 0 := by
  have hγ0 : 0 < γ := by linarith
  set x := -Real.exp (-2 / γ) / γ with hx
  have hxneg : x < 0 := by
    rw [hx, neg_div]; exact neg_neg_of_pos (div_pos (Real.exp_pos _) hγ0)
  have hxge : -Real.exp (-1) ≤ x := by
    rw [hx, neg_div, neg_le_neg_iff, div_le_iff₀ hγ0]
    have hl : 1 - 1 / γ ≤ Real.log γ := by
      have := Real.one_sub_inv_le_log_of_pos hγ0; simpa [one_div] using this
    have : -2 / γ ≤ -1 + Real.log γ := by
      have : -2 / γ ≤ -1 / γ := by
        apply div_le_div_of_nonneg_right (by norm_num) hγ0.le
      have e : -1 / γ = -1 + (1 - 1 / γ) := by ring
      linarith
    calc Real.exp (-2 / γ) ≤ Real.exp (-1 + Real.log γ) := Real.exp_le_exp.mpr this
      _ = Real.exp (-1) * γ := by rw [Real.exp_add, Real.exp_log hγ0]
  have hex : ∃ y : ℝ, -1 ≤ y ∧ y * Real.exp y = x := by
    have hc : ContinuousOn (fun y : ℝ => y * Real.exp y) (Set.Icc (-1) 0) := by fun_prop
    have := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hc
    have hmem : x ∈ Set.Icc ((-1 : ℝ) * Real.exp (-1)) (0 * Real.exp 0) := by
      refine ⟨by linarith [show (-1:ℝ) * Real.exp (-1) = -Real.exp (-1) by ring], by simp; linarith⟩
    obtain ⟨y, hy, hyx⟩ := this hmem
    exact ⟨y, hy.1, hyx⟩
  have hW : -1 ≤ lambertW x ∧ lambertW x * Real.exp (lambertW x) = x := by
    unfold lambertW; rw [dif_pos hex]; exact Classical.choose_spec hex
  set w := lambertW x
  have hwneg : w < 0 := by
    by_contra h; rw [not_lt] at h
    have := mul_nonneg h (Real.exp_pos w).le
    linarith [hW.2]
  have hl : lam2 γ = γ * w + 1 := rfl
  have hpos : 0 < -γ * w := by nlinarith
  have heq : -γ * w = Real.exp (-2 / γ - w) := by
    rw [Real.exp_sub]
    rw [eq_div_iff (Real.exp_pos w).ne']
    have := hW.2
    rw [hx] at this
    field_simp at this ⊢
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hl]; nlinarith [hW.1]
  · rw [hl]; nlinarith
  · have : 1 - lam2 γ = -γ * w := by rw [hl]; ring
    rw [this, heq, Real.log_exp]
    rw [hl]; field_simp; ring

/-- `hfun γ ≤ 0` iff `(1−t)² ≤ −t ln t` with `t = 1 − 1/√(γ+1)`. -/
lemma eq12_hfun_iff (γ : ℝ) (hγ : 1 ≤ γ) :
    hfun γ ≤ 0 ↔
      (1 - (1 - 1 / Real.sqrt (γ + 1))) ^ 2 ≤ Real.negMulLog (1 - 1 / Real.sqrt (γ + 1)) := by
  set s := Real.sqrt (γ + 1) with hs
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt (by norm_num)]; linarith
  have hss : s ^ 2 = γ + 1 := by rw [hs, Real.sq_sqrt (by linarith)]
  have hs0 : 0 < s := by linarith
  unfold hfun Real.negMulLog
  rw [← hs]
  set L := Real.log (1 - 1 / s)
  have hγe : γ = s ^ 2 - 1 := by linarith
  rw [hγe]
  have e1 : (1 - (1 - 1 / s)) ^ 2 = 1 / s ^ 2 := by field_simp; ring
  have e2 : -(1 - 1 / s) * L = -((s - 1) / s) * L := by field_simp
  rw [e1, e2]
  rw [div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have : -((s - 1) / s) * L * s ^ 2 = -(s - 1) * s * L := by field_simp
    rw [this]
    nlinarith
  · intro h
    have : -((s - 1) / s) * L * s ^ 2 = -(s - 1) * s * L := by field_simp
    rw [this] at h
    nlinarith

lemma eq12_transfer (t₁ t₂ : ℝ) (h0 : 0 < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1)
    (h : (1 - t₁) ^ 2 ≤ Real.negMulLog t₁) : (1 - t₂) ^ 2 ≤ Real.negMulLog t₂ := by
  rcases eq_or_lt_of_le h2 with rfl | h2'
  · simp
  have ht1 : t₁ < 1 := lt_of_le_of_lt h12 h2'
  have hne : 1 - t₁ ≠ 0 := by linarith
  set θ := (1 - t₂) / (1 - t₁) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
  have hcomb : θ * t₁ + (1 - θ) * 1 = t₂ := by
    rw [hθ]; field_simp; ring
  have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr h0.le) (Set.mem_Ici.mpr zero_le_one)
    hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul, Real.negMulLog_one, mul_zero, add_zero] at hc
  rw [hcomb] at hc
  have hθt : 1 - t₂ = θ * (1 - t₁) := by rw [hθ]; field_simp
  rw [hθt]
  have : θ * (1 - t₁) ^ 2 ≤ θ * Real.negMulLog t₁ := mul_le_mul_of_nonneg_left h hθ0
  nlinarith [sq_nonneg (1 - t₁), mul_nonneg hθ0 (by linarith : (0:ℝ) ≤ 1 - θ)]

lemma eq12_hfun_cont : ContinuousOn hfun (Set.Ici 1) := by
  intro γ hγ
  have hγ' : (1 : ℝ) ≤ γ := hγ
  have hs1 : 1 < Real.sqrt (γ + 1) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hne : 1 - 1 / Real.sqrt (γ + 1) ≠ 0 := by
    have : 1 / Real.sqrt (γ + 1) < 1 := by rw [div_lt_one (by linarith)]; exact hs1
    linarith
  have hsne : Real.sqrt (γ + 1) ≠ 0 := by linarith
  unfold hfun
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

lemma eq12_gamma0 : 1 ≤ gamma0 ∧ hfun gamma0 ≤ 0 := by
  have hcl : IsClosed {γ : ℝ | 1 ≤ γ ∧ hfun γ ≤ 0} :=
    eq12_hfun_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hne : ({γ : ℝ | 1 ≤ γ ∧ hfun γ ≤ 0}).Nonempty := by
    refine ⟨3, by norm_num, ?_⟩
    unfold hfun
    have : Real.sqrt (3 + 1) = 2 := by
      rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    have := Real.log_two_gt_d9
    nlinarith
  have hbdd : BddBelow {γ : ℝ | 1 ≤ γ ∧ hfun γ ≤ 0} := ⟨1, fun γ h => h.1⟩
  exact hcl.csInf_mem hne hbdd

theorem solution (γ : ℝ) (hγ : LiquidWelfareFPA.gamma0 ≤ γ) :
    γ * LiquidWelfareFPA.lam2 γ / (1 - LiquidWelfareFPA.lam2 γ) ≤
      1 + 1 / LiquidWelfareFPA.lam2 γ := by
  obtain ⟨hg1, hg0⟩ := eq12_gamma0
  have hγ1 : 1 ≤ γ := le_trans hg1 hγ
  -- hfun γ ≤ 0
  have hh : hfun γ ≤ 0 := by
    rw [eq12_hfun_iff γ hγ1]
    have h0 := (eq12_hfun_iff gamma0 hg1).1 hg0
    have hs0 : 1 < Real.sqrt (gamma0 + 1) := by rw [Real.lt_sqrt (by norm_num)]; linarith
    apply eq12_transfer _ _ _ _ _ h0
    · have : 1 / Real.sqrt (gamma0 + 1) < 1 := by rw [div_lt_one (by linarith)]; exact hs0
      linarith
    · have : Real.sqrt (gamma0 + 1) ≤ Real.sqrt (γ + 1) := Real.sqrt_le_sqrt (by linarith)
      have : 1 / Real.sqrt (γ + 1) ≤ 1 / Real.sqrt (gamma0 + 1) :=
        one_div_le_one_div_of_le (by linarith) this
      linarith
    · have : 0 ≤ 1 / Real.sqrt (γ + 1) := by positivity
      linarith
  set s := Real.sqrt (γ + 1) with hs
  have hs1 : 1 < s := by rw [hs, Real.lt_sqrt (by norm_num)]; linarith
  have hss : s ^ 2 = γ + 1 := by rw [hs, Real.sq_sqrt (by linarith)]
  -- f(1/s) ≥ 0
  have hf1 : 0 ≤ -γ * Real.log (1 - 1 / s) - 1 / s - 1 := by
    unfold hfun at hh
    rw [← hs] at hh
    have : -γ * Real.log (1 - 1 / s) - 1 / s - 1 =
        -(1 + s + γ * s * Real.log (1 - 1 / s)) / s := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by linarith)
  obtain ⟨hl0, hl1, hleq⟩ := eq12_lam2 γ hγ1
  set l := lam2 γ
  have hlpos : 0 < l := by
    by_contra h; rw [not_lt] at h
    have := eq12_f_mono γ l 0 hl0 h (by norm_num)
    simp at this
    linarith
  have hlu : 1 / s < 1 := by rw [div_lt_one (by linarith)]; exact hs1
  have hle : l ≤ 1 / s := by
    by_contra h; rw [not_le] at h
    have hsp : 0 < 1 / s := by positivity
    have := eq12_f_strict γ (1 / s) l (by linarith) h hl1
    linarith
  have h1l : 0 < 1 - l := by linarith
  rw [div_le_iff₀ h1l]
  have hl2 : l ^ 2 * s ^ 2 ≤ 1 := by
    have : l * s ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hle; exact hle
    nlinarith [mul_pos hlpos (by linarith : (0:ℝ) < s)]
  rw [hss] at hl2
  have : (1 + 1 / l) * (1 - l) = (1 - l ^ 2) / l := by field_simp; ring
  rw [this, le_div_iff₀ hlpos]
  nlinarith
