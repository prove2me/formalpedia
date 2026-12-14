-- Prove2me | Definitions.hex_00.hex_01.Def_V2T31_TIIFirst_free
-- name    : V2T31_TIIFirst_free
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T07:52:48.113901+00:00
-- url     : https://prove2.me/theorems/0001963b-0d41-57c4-9b12-e913b85ac61b
-- title:
--   TII inputs and typeII_first (gamma-free clone)
-- statement:
--   Gamma-free clone of V2T31_TIIFirst: the TIIInputs class and typeII_first theorem with all imports routed to the gamma-free TGRZ_TypeIDefs2_free. Identical proof bodies.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
import Definitions.hex_86.hex_ba.Def_V2T26_FirstChoiceMain
import Definitions.hex_3a.hex_06.Def_V2T27_FirstChoiceT
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs

set_option maxRecDepth 4000000
set_option maxHeartbeats 1600000

open Real

namespace TernaryGoldbach.MinorArcs

theorem neg_log_one_sub_inv_le {T : ℝ} (hT : 2 ≤ T) : -Real.log (1 - 1 / T) ≤ 2 / T := by
  have hT0 : 0 < T := by linarith
  have hpos : 0 < 1 - 1 / T := by
    have : 1 / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT0 (by norm_num)]; linarith
    linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - 1 / T) by positivity)
  rw [one_div (1 - 1 / T), Real.log_inv] at h
  have hT1 : T - 1 ≠ 0 := by linarith
  have e : (1 - 1 / T)⁻¹ - 1 = 1 / (T - 1) := by field_simp; ring
  rw [e] at h
  have : 1 / (T - 1) ≤ 2 / T := by
    rw [div_le_div_iff₀ (by linarith) hT0]; linarith
  linarith

theorem log_div_UV_le {x T t U V : ℝ} (hT : 2 ≤ T) (ht0 : 0 < t) (hx0 : 0 < x)
    (hUV0 : 0 < U * V) (hUV1 : (1 - 1 / T) * (x / (2 * √t)) ≤ U * V) :
    Real.log (x / (U * V)) ≤ Real.log (4 * t) / 2 + 2 / T := by
  have hT0 : 0 < T := by linarith
  have hpos : 0 < 1 - 1 / T := by
    have : 1 / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT0 (by norm_num)]; linarith
    linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hxuv : x / (U * V) ≤ 2 * √t / (1 - 1 / T) := by
    rw [div_le_div_iff₀ hUV0 hpos]
    have := mul_le_mul_of_nonneg_left hUV1 (show (0 : ℝ) ≤ 2 * √t by positivity)
    have e : 2 * √t * ((1 - 1 / T) * (x / (2 * √t))) = x * (1 - 1 / T) := by field_simp
    linarith
  have hlog : Real.log (2 * √t / (1 - 1 / T)) = Real.log (4 * t) / 2 - Real.log (1 - 1 / T) := by
    rw [Real.log_div (by positivity) hpos.ne']
    congr 1
    rw [show 4 * t = (2 * √t) ^ 2 by rw [mul_pow, Real.sq_sqrt ht0.le]; norm_num,
      Real.log_pow]; push_cast; ring
  have := neg_log_one_sub_inv_le hT
  calc Real.log (x / (U * V)) ≤ Real.log (2 * √t / (1 - 1 / T)) :=
        Real.log_le_log (by positivity) hxuv
    _ ≤ _ := by rw [hlog]; linarith

theorem log_le_lin {T : ℝ} (hT : 0 < T) : Real.log T ≤ 15 + T / 6e6 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < T / 6e6 by positivity)
  rw [Real.log_div hT.ne' (by norm_num)] at h1
  have h2 : Real.log 6e6 ≤ 16 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (6e6 : ℝ) ≤ 2.7182818283 ^ 16 := by norm_num
      _ ≤ rexp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) this.le 16
      _ = rexp 16 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

theorem logL_le {T t : ℝ} (hT : 0 < T) (ht : 2 ≤ t) :
    Real.log (9 * T / (2.004 * t)) ≤ 16 + T / 6e6 := by
  have h1 := log_le_lin hT
  have : Real.log (9 * T / (2.004 * t)) ≤ Real.log T + 1 := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log hT]
    have : (2.7 : ℝ) ≤ rexp 1 := by have := Real.exp_one_gt_d9; linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 : T * 2.7 * (2.004 * 2) ≤ T * rexp 1 * (2.004 * t) := by gcongr
    nlinarith
  linarith

theorem div_one_add_le_log {z : ℝ} (hz : 0 ≤ z) : z / (1 + z) ≤ Real.log (1 + z) := by
  have h := Real.add_one_le_exp (-(z / (1 + z)))
  have hpos : 0 < 1 + z := by linarith
  rw [Real.le_log_iff_exp_le hpos]
  have e1 : -(z / (1 + z)) + 1 = 1 / (1 + z) := by field_simp; ring
  rw [e1] at h
  have : rexp (z / (1 + z)) * rexp (-(z / (1 + z))) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp := Real.exp_pos (z / (1 + z))
  have h2 : rexp (z / (1 + z)) * (1 / (1 + z)) ≤ rexp (z / (1 + z)) * rexp (-(z / (1 + z))) :=
    mul_le_mul_of_nonneg_left h hexp.le
  rw [this] at h2
  rw [mul_one_div, div_le_one hpos] at h2
  exact h2

theorem logVc_ge {T t c V : ℝ} (hT : 6e6 ≤ T) (ht0 : 0 < t) (hc0 : 0 < c) (hc : c ≤ 1.0015 * t)
    (hV1 : 9 * T / 2 - 1 ≤ V) :
    Real.log (9 * T / (2.004 * t)) + 0.00048 ≤ Real.log (V / c) := by
  have hT0 : 0 < T := by linarith
  have h1 : 1.00049 * (9 * T / (2.004 * t)) ≤ V / c := by
    rw [le_div_iff₀ hc0]
    have : 1.00049 * (9 * T / (2.004 * t)) * c ≤ 1.00049 * (9 * T / (2.004 * t)) * (1.0015 * t) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have e : 1.00049 * (9 * T / (2.004 * t)) * (1.0015 * t) = 1.00049 * 1.0015 / 2.004 * 9 * T := by
      field_simp
    nlinarith
  have h2 : Real.log (1.00049 * (9 * T / (2.004 * t))) =
      Real.log 1.00049 + Real.log (9 * T / (2.004 * t)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  have h3 : 0.00048 ≤ Real.log 1.00049 := by
    have := div_one_add_le_log (show (0 : ℝ) ≤ 0.00049 by norm_num)
    norm_num at this ⊢; linarith
  calc Real.log (9 * T / (2.004 * t)) + 0.00048 ≤ Real.log (1.00049 * (9 * T / (2.004 * t))) := by
        rw [h2]; linarith
    _ ≤ _ := Real.log_le_log (by positivity) h1

theorem two_div_le_of_z {T z : ℝ} (hT : 6e6 ≤ T) (hz : 1 / (16 + T / 6e6) ≤ z) :
    2 / T ≤ 0.0005 * (z / (1 + z)) := by
  have hT0 : 0 < T := by linarith
  set A := 16 + T / 6e6 with hA
  have hA0 : 0 < A := by positivity
  have hw : 0 < 1 / A := by positivity
  have hz0 : 0 < z := lt_of_lt_of_le hw hz
  have hmono : (1 / A) / (1 + 1 / A) ≤ z / (1 + z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e : (1 / A) / (1 + 1 / A) = 1 / (A + 1) := by field_simp
  rw [e] at hmono
  have : 2 / T ≤ 0.0005 * (1 / (A + 1)) := by
    rw [div_le_iff₀ hT0, show 0.0005 * (1 / (A + 1)) * T = 0.0005 * T / (A + 1) by ring,
      le_div_iff₀ (by positivity), hA]
    nlinarith
  nlinarith


theorem typeII_main_le {x T t c U V : ℝ} (hT : 6e6 ≤ T) (hx : x = T ^ 3) (ht2 : 2 ≤ t)
    (htT : t ≤ T / 3) (hct : t ≤ c) (hc : c ≤ 1.0015 * t) (hU : 0 < U) (hV1 : 9 * T / 2 - 1 ≤ V)
    (hUV1 : (1 - 1 / T) * (x / (2 * √t)) ≤ U * V) (hUV2 : U * V ≤ x)
    (hζ : 8 * zeta3 * √(x / V) / U ≤ 0.2355) :
    √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U)) ≤
      √(Cxt T t * (Real.log t + 0.002) + Real.log (4 * t) / 2) *
        √(0.30214 * Real.log t + 0.7468) := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hV0 : 0 < V := by linarith
  have hUV0 : 0 < U * V := by positivity
  set Λ₀ := Real.log (x / (U * V)) with hΛ₀
  have hΛ0 : 0 ≤ Λ₀ := Real.log_nonneg (by rw [le_div_iff₀ hUV0]; linarith)
  have hΛ1 : Λ₀ ≤ Real.log (4 * t) / 2 + 2 / T := log_div_UV_le (by linarith) ht0 hx0 hUV0 hUV1
  set L := Real.log (9 * T / (2.004 * t)) with hL
  have hL1 : 2 ≤ L := two_le_logL ht0 htT
  have hL2 : L ≤ 16 + T / 6e6 := logL_le hT0 ht2
  have hVc : L + 0.00048 ≤ Real.log (V / c) := logVc_ge hT ht0 hc0 hc hV1
  have hlogVc : 0 < Real.log (V / c) := by linarith
  have hid : Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)) =
      Real.log (1 + Λ₀ / Real.log (V / c)) := by
    have e : Real.log (x / U / c) = Real.log (V / c) + Λ₀ := by
      rw [hΛ₀, ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    rw [e, ← Real.log_div (by positivity) hlogVc.ne']
    congr 1; field_simp
  have h4t : 2 ≤ Real.log (4 * t) := two_le_log_four_mul ht2
  have hratio : Λ₀ / Real.log (V / c) ≤ Real.log (4 * t) / (2 * L) := by
    rw [div_le_div_iff₀ hlogVc (by linarith)]
    have h1 : 4 * L / T ≤ 0.00048 * Real.log (4 * t) := by
      rw [div_le_iff₀ hT0]
      nlinarith
    have e : (Real.log (4 * t) / 2 + 2 / T) * (2 * L) = Real.log (4 * t) * L + 4 * L / T := by
      field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hΛ1 (show 0 ≤ 2 * L by linarith)
    have h3 := mul_le_mul_of_nonneg_left hVc (show 0 ≤ Real.log (4 * t) by linarith)
    nlinarith
  have hC : Real.log (1 + Λ₀ / Real.log (V / c)) ≤ Cxt T t := by
    unfold Cxt
    exact Real.log_le_log (by positivity) (by rw [← hL]; linarith)
  have hC0 : 0 ≤ Real.log (1 + Λ₀ / Real.log (V / c)) := Real.log_nonneg (by
    have : 0 ≤ Λ₀ / Real.log (V / c) := div_nonneg hΛ0 hlogVc.le
    linarith)
  have hCt0 : 0 ≤ Cxt T t := hC0.trans hC
  have hCge : 2 / T ≤ 0.0005 * Cxt T t := by
    have hz0 : 0 ≤ Real.log (4 * t) / (2 * L) := by positivity
    have hzlow : 1 / (16 + T / 6e6) ≤ Real.log (4 * t) / (2 * L) :=
      calc 1 / (16 + T / 6e6) ≤ 1 / L := one_div_le_one_div_of_le (by linarith) hL2
        _ = 2 / (2 * L) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h4t (by linarith)
    have h1 := two_div_le_of_z hT hzlow
    have h2 : Real.log (4 * t) / (2 * L) / (1 + Real.log (4 * t) / (2 * L)) ≤ Cxt T t := by
      unfold Cxt; rw [← hL]; exact div_one_add_le_log hz0
    linarith
  have hlogc : Real.log c ≤ Real.log t + 0.0015 := by
    have h1 : Real.log c ≤ Real.log (1.0015 * t) := Real.log_le_log hc0 hc
    rw [Real.log_mul (by norm_num) ht0.ne'] at h1
    have : Real.log 1.0015 ≤ 0.0015 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.0015 by norm_num)
      linarith
    linarith
  have hlogc0 : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hA : Λ₀ + Real.log c * (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c))) ≤
      Cxt T t * (Real.log t + 0.002) + Real.log (4 * t) / 2 := by
    rw [hid]
    have h1 : Real.log c * Real.log (1 + Λ₀ / Real.log (V / c)) ≤ (Real.log t + 0.0015) * Cxt T t :=
      mul_le_mul hlogc hC hC0 (by linarith)
    nlinarith
  have hB : 0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U ≤ 0.30214 * Real.log t + 0.7468 := by
    have hl4 : Real.log (4 * t) = 2 * Real.log 2 + Real.log t := by
      rw [Real.log_mul (by norm_num) ht0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have := Real.log_two_lt_d9
    have : 2 / T ≤ 1e-6 := by rw [div_le_iff₀ hT0]; linarith
    nlinarith
  have hB0 : 0 ≤ 0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U := by
    have := zeta3_nonneg; positivity
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (mul_le_mul hA hB hB0 (by positivity))

end TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs


/-- The three deep inputs of [H, (6.37), (6.40), (6.60)-(6.61)]. -/
class TIIInputs where
  h637 : ∀ {α x Q : ℝ} {a k : ℤ} {q : ℕ}, 1 ≤ q → IsCoprime a (q : ℤ) →
    |2 * α - a / q - k| ≤ 1 / (q * Q) → 0 < x → ∀ {U V : ℕ}, 1 ≤ U → (2000000 : ℝ) ≤ V →
    (V : ℝ) ≤ x / U → 3.5 * (x / U) ≤ Q → 2 * rexp 1 * q ≤ V →
    ‖Helfgott.typeIIbook α x U V‖ ≤
      x / √(2 * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V
  h640 : ∀ {α x δ Q : ℝ} {a k : ℤ} {q : ℕ}, 1 ≤ q → IsCoprime a (q : ℤ) →
    2 * α = a / q + δ / x + k → |δ / x| ≤ 1 / (q * Q) → 8 ≤ |δ| → 0 < x →
    x ≤ Q ^ 2 → ∀ {U V : ℕ}, 1 ≤ U → (2000000 : ℝ) ≤ V → (V : ℝ) ≤ x / U →
    |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ V →
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖Helfgott.typeIIbook α x U V‖ ≤
      2 * x / √(|δ| * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V
  hrest : ∀ {T t c : ℝ} {q : ℕ}, 6e6 ≤ T → 2 ≤ t → t ≤ T / 3 → t ≤ c → c ≤ 1.0015 * t →
    1 ≤ q → (q : ℝ) ≤ T →
    4 * √(TernaryGoldbach.MinorArcs.kap1 (T ^ 3) (TernaryGoldbach.MinorArcs.U1 T t) (TernaryGoldbach.MinorArcs.V1 T) * q * T ^ 3 / (2 * Nat.totient q)) *
        (2 * √(T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t) + √(Real.log c) * (2 * rexp 1 * √c +
          4 * √(T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t / Real.log (T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t / c)))) +
      8 * 1.4262 * T ^ 3 * √(TernaryGoldbach.MinorArcs.kap1 (T ^ 3) (TernaryGoldbach.MinorArcs.U1 T t) (TernaryGoldbach.MinorArcs.V1 T) * (1 / 2 + 1 / TernaryGoldbach.MinorArcs.U1 T t)) / √(TernaryGoldbach.MinorArcs.V1 T) ≤
      3.2 * (T ^ 2 * √T)

variable [TIIInputs] in
theorem typeII_first {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    ‖Helfgott.typeIIbook α (T ^ 3) (U1 T (delta0 δ * q)) (V1 T)‖ ≤
      T ^ 3 / √(delta0 δ * Nat.totient q) *
          (√(Cxt T (delta0 δ * q) * (Real.log (delta0 δ * q) + 0.002) +
              Real.log (4 * (delta0 δ * q)) / 2) *
            √(0.30214 * Real.log (delta0 δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by
  obtain ⟨hδq, ht2, htT⟩ := first_choice_t hT h hqT
  have h' := h
  obtain ⟨hq, hcop, ⟨k, h2α⟩, hδQ, hqQ⟩ := h'
  set t := delta0 δ * q with ht
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU := U1_ge hT ht0 htT
  have hU1 : 1 ≤ U1 T t := by
    have h3 := sqrt_ge_2449 hT
    have : (1 : ℝ) ≤ U1 T t := le_trans (by nlinarith) hU
    exact_mod_cast this
  have hU0 : (0 : ℝ) < U1 T t := by exact_mod_cast hU1
  have hV := V1_ge hT0
  have hUV := U1V1_le hT0 ht0
  have hUVx : (U1 T t : ℝ) * V1 T ≤ T ^ 3 := by
    refine hUV.trans (div_le_self (by positivity) ?_)
    have : (1 : ℝ) ≤ √t := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hVU : (V1 T : ℝ) ≤ T ^ 3 / U1 T t := by
    rw [le_div_iff₀ hU0]; linarith
  have hxU := div_U1_le hT ht0 htT
  have hsT := sqrt_ge_2449 hT
  have hst : √t ≤ √T := Real.sqrt_le_sqrt (by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hUV1 := U1V1_ge hT ht0 htT
  have hζ := zeta_term_le hT ht0 htT
  by_cases hδ8 : |δ| < 8
  · -- `δ₀ = 2`: (6.37).
    have hd0 : delta0 δ = 2 := by unfold delta0; rw [max_eq_left (by linarith)]
    have htq : t = 2 * q := by rw [ht, hd0]
    have hα : |2 * α - a / q - k| ≤ 1 / (q * (3 / 4 * T ^ 2)) := by
      rw [show 2 * α - a / q - k = δ / T ^ 3 by rw [h2α]; ring]; exact hδQ
    have := TIIInputs.h637 (Q := 3 / 4 * T ^ 2) hq hcop hα (by positivity) hU1 (by linarith) hVU
      (by
        calc 3.5 * (T ^ 3 / U1 T t) ≤ 3.5 * (9.0001 * (T * √t)) := by gcongr
          _ ≤ 3.5 * (9.0001 * (T * √T)) := by gcongr
          _ ≤ 3 / 4 * T ^ 2 := by
            have : T * √T * √T = T ^ 2 := sqrt_mul_self_eq hT0.le
            nlinarith)
      (by
        have : rexp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        nlinarith)
    refine this.trans ?_
    have hmain := typeII_main_le (x := T ^ 3) (c := 2 * q) hT rfl ht2 htT (by rw [htq])
      (by rw [htq]; linarith) hU0 hV hUV1 hUVx hζ
    have hrest := TIIInputs.hrest (c := 2 * q) hT ht2 htT (by rw [htq]) (by rw [htq]; linarith) hq
      (by linarith)
    rw [hd0]
    have hx0 : (0 : ℝ) ≤ T ^ 3 / √(2 * Nat.totient q) := by positivity
    have := mul_le_mul_of_nonneg_left hmain hx0
    linarith
  · -- `δ₀ = |δ|/4`: (6.40).
    push Not at hδ8
    have hd0 : delta0 δ = |δ| / 4 := by unfold delta0; rw [max_eq_right (by linarith)]
    set ε₁ := T ^ 3 / (2 * U1 T t * (3 / 4 * T ^ 2)) with hε₁
    have hε₁0 : 0 ≤ ε₁ := by positivity
    have hε₁1 : ε₁ ≤ 0.0015 := by
      rw [hε₁, div_le_iff₀ (by positivity)]
      have h1 : 0.0015 * (2 * (0.1924 * (T * √T)) * (3 / 4 * T ^ 2)) ≤
          0.0015 * (2 * (U1 T t : ℝ) * (3 / 4 * T ^ 2)) := by gcongr
      have h2 : T ^ 3 ≤ 0.0015 * (2 * (0.1924 * (T * √T)) * (3 / 4 * T ^ 2)) := by
        have e : 0.0015 * (2 * (0.1924 * (T * √T)) * (3 / 4 * T ^ 2)) =
            0.0004329 * T ^ 2 * (T * √T) := by ring
        rw [e]
        have h5 : T * 2449 ≤ T * √T := mul_le_mul_of_nonneg_left hsT hT0.le
        have h6 : 0 < T ^ 2 := by positivity
        nlinarith
      linarith
    have hc' : |δ| * q * (1 + ε₁) / 4 = t * (1 + ε₁) := by rw [ht, hd0]; ring
    have := TIIInputs.h640 (Q := 3 / 4 * T ^ 2) hq hcop h2α hδQ hδ8 (by positivity)
      (by nlinarith) hU1 (by linarith) hVU
      (by
        rw [← hε₁, hc']
        have he : rexp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        have h1 : t * (1 + ε₁) ≤ T / 3 * 1.0015 :=
          mul_le_mul htT (by linarith) (by linarith) (by linarith)
        have h2 : t * (1 + ε₁) * rexp 1 ≤ T / 3 * 1.0015 * 2.7182818286 :=
          mul_le_mul h1 he (Real.exp_pos 1).le (by positivity)
        linarith)
    simp only [] at this
    rw [← hε₁, hc'] at this
    refine this.trans ?_
    have hct' : t ≤ t * (1 + ε₁) := le_mul_of_one_le_right ht0.le (by linarith)
    have hc'' : t * (1 + ε₁) ≤ 1.0015 * t := by
      rw [mul_comm 1.0015]; exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
    have hmain := typeII_main_le (x := T ^ 3) (c := t * (1 + ε₁)) hT rfl ht2 htT hct' hc'' hU0 hV
      hUV1 hUVx hζ
    have hrest := TIIInputs.hrest (c := t * (1 + ε₁)) hT ht2 htT hct' hc'' hq (by linarith)
    have e : 2 * T ^ 3 / √(|δ| * Nat.totient q) = T ^ 3 / √(delta0 δ * Nat.totient q) := by
      rw [hd0, show |δ| * (Nat.totient q : ℝ) = 2 ^ 2 * (|δ| / 4 * Nat.totient q) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      field_simp
    rw [e]
    have hx0 : (0 : ℝ) ≤ T ^ 3 / √(delta0 δ * Nat.totient q) := by positivity
    have := mul_le_mul_of_nonneg_left hmain hx0
    linarith



end TernaryGoldbach.MinorArcs


