-- Prove2me | Definitions.hex_72.hex_28.Def_TG29c5
-- name    : TG29c5
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:42:54.579594+00:00
-- url     : https://prove2.me/theorems/722818ff-c4b2-57b2-aa1d-eb08046adbed
-- title:
--   Type I port chunk TG29c5
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG29c5
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_d6.hex_41.Def_TG28e2
import Definitions.hex_a1.hex_41.Def_TG28_split
import Definitions.hex_4a.hex_9c.Def_TG19
import Definitions.hex_19.hex_14.Def_TG29c4

import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real
namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
theorem b_M3_le {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (_hq : (q : ℝ) ≤ T / 6) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) * (√((T ^ 3) ^ 2 / (2 * |δ| * q) +
      (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) * (2 / 3 *
      (Real.log (8 * |δ| * q) * √(Real.log (8 * |δ| * q)) - Real.log (V2 T) * √(Real.log (V2 T)))) +
      √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√(Real.log (V2 T)) + 1 / √(Real.log (V2 T))) /
        √(V2 T) +
      √(T ^ 3) * √(Real.log (8 * |δ| * q)) * √(8 * |δ| * q))) ≤
    4 * (0.49075 * (0.612373 * (3.4658 * √(Real.log T + 2.3672)) +
      0.0019072 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
      0.70712 * 1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
      0.02158 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  have hT0 : 0 < T := by linarith
  have hsT := sqrt_ge_2449 hT
  have hss : √T * √T = T := Real.mul_self_sqrt hT0.le
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hV := V2_ge' hT
  have hVle := V2_le hT0
  have hV0 : (0 : ℝ) < V2 T := by linarith
  have hxU := xU2_le hT
  set D := |δ| * q with hDdef
  have hD0 : 0 < D := by linarith
  set u := 3 * D / (4 * T) with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ (by positivity)]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hDu : D = 4 * T / 3 * u := by rw [hudef]; field_simp
  have h8D' : 8 * |δ| * q = 8 * D := by rw [hDdef]; ring
  have h8D : 8 * D ≤ T ^ 3 / U2 T := by
    have : 8 * D ≤ 2792 * T := by linarith
    have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [xU2_ge hT]
  have hpos8 : 0 < 8 * |δ| * q := by rw [h8D']; linarith
  -- logs.
  set A := Real.log (8 * |δ| * q) with hAdef
  set Vl := Real.log (V2 T) with hVldef
  have hVl1 : 1 ≤ Vl := by
    rw [hVldef, Real.le_log_iff_exp_le hV0]; linarith [Real.exp_one_lt_d9, V2_ge_50000 hT]
  have hVlL : Vl ≤ L - 1.0986 := by
    have := Real.log_le_log hV0 hVle
    rw [Real.log_div hT0.ne' (by norm_num)] at this; rw [hVldef, hLdef]; linarith [log3_ge]
  have hVA : Vl ≤ A := Real.log_le_log hV0 (by rw [h8D']; linarith)
  have hA1 : A ≤ L + 2.3672 + ℓ := by
    have : 8 * |δ| * q = T * (32 / 3) * u := by rw [h8D', hDu]; ring
    rw [hAdef, this, Real.log_mul (by positivity) hu0.ne', Real.log_mul hT0.ne' (by norm_num)]
    linarith [log_32_3_le]
  have hA2 : A ≤ 2 * L - 7.1106 := by
    have h1 : 8 * |δ| * q ≤ T ^ 2 / 1224.99 := by rw [h8D']; linarith
    have := Real.log_le_log hpos8 h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
    push_cast at this; rw [hAdef, hLdef]; linarith [log_1224_ge]
  have hAV1 : A - Vl ≤ 3.4658 + ℓ := by
    have h1 : 8 * |δ| * q / V2 T ≤ 32.0004 * u := by
      rw [div_le_iff₀ hV0, h8D', hDu]; nlinarith [mul_le_mul_of_nonneg_left hV hu0.le, mul_pos hu0 hT0]
    have := Real.log_le_log (div_pos hpos8 hV0) h1
    rw [Real.log_div hpos8.ne' hV0.ne', Real.log_mul (by norm_num) hu0.ne'] at this
    rw [hAdef, hVldef, hℓdef]; linarith [log_32_le]
  have hAV2 : A - Vl ≤ L - 6.0119 := by
    have h1 : 8 * |δ| * q / V2 T ≤ T / 408.32 := by
      rw [div_le_div_iff₀ hV0 (by norm_num)]
      have : 8 * |δ| * q * 1224.99 ≤ T ^ 2 := by
        have := h8D.trans hxU; rw [h8D']; rwa [le_div_iff₀ (by norm_num)] at this
      nlinarith [mul_le_mul_of_nonneg_left hV hT0.le]
    have := Real.log_le_log (div_pos hpos8 hV0) h1
    rw [Real.log_div hpos8.ne' hV0.ne', Real.log_div hT0.ne' (by norm_num)] at this
    rw [hAdef, hVldef, hLdef]; linarith [log_408326_ge]
  have hA0 : 0 ≤ A := by linarith
  have hκ := kap1_le_second hT
  have hsκ : √(kap1 (T ^ 3) (U2 T) (V2 T)) ≤ 0.49075 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  -- `ρ = 349/6T`.
  have hQ0 : 0 < Q2 T := by unfold Q2; positivity
  have hρQ : (1 - T / 6 / Q2 T) * Q2 T ≥ 0.99999 * Q2 T := by
    have : T / 6 / Q2 T ≤ 0.00001 := by
      unfold Q2; rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hρ0 : 0.99999 ≤ 1 - T / 6 / Q2 T := by
    have : T / 6 / Q2 T ≤ 0.00001 := by
      unfold Q2; rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hW : 2 / 3 * (A * √A - Vl * √Vl) ≤ √A * (A - Vl) :=
    three_halves_sub_le (by linarith) hVA
  have hW0 : 0 ≤ 2 / 3 * (A * √A - Vl * √Vl) := by
    have := Real.sqrt_le_sqrt hVA
    have : 0 ≤ √Vl := Real.sqrt_nonneg _
    nlinarith
  -- `√M ≤ x/√(2D) + x/(4√((1-ρ)Q₀))`.
  have hM : √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) ≤
      0.612373 * (T ^ 2 * √T) / √u + 0.0019072 * (T ^ 2 * √T) := by
    have h1 : √((T ^ 3) ^ 2 / (2 * |δ| * q)) ≤ 0.612373 * (T ^ 2 * √T) / √u := by
      have hsu : 0 < √u := Real.sqrt_pos.2 hu0
      rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, mul_pow, sq (√T), hss,
        Real.sq_sqrt hu0.le, show 2 * |δ| * q = 2 * D by rw [hDdef]; ring, hDu,
        div_le_div_iff₀ (by positivity) hu0]
      nlinarith [pow_pos hT0 5, mul_pos (pow_pos hT0 6) hu0]
    have h2 : √((T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) ≤ 0.0019072 * (T ^ 2 * √T) := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
      have h3 : 16 * (0.99999 * Q2 T) ≤ 16 * ((1 - T / 6 / Q2 T) * Q2 T) := by linarith
      have h4 : (0.0019072 * (T ^ 2 * √T)) ^ 2 = 0.0019072 ^ 2 * T ^ 5 := by
        rw [mul_pow, mul_pow, sq (√T), hss]; ring
      rw [h4]; unfold Q2 at h3 ⊢
      have hTT : 2449 ^ 2 ≤ T := by nlinarith
      nlinarith [pow_pos hT0 6, pow_pos hT0 7]
    have h12 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb => by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    refine (h12 _ _ (by positivity) (by positivity)).trans (by linarith)
  -- piece 1a.
  have hP1a : 0.612373 * (T ^ 2 * √T) / √u * (√A * (A - Vl)) ≤
      0.612373 * (3.4658 * √(L + 2.3672)) * (T ^ 2 * √T) := by
    have hsu : 0 < √u := Real.sqrt_pos.2 hu0
    have hk : √A * (A - Vl) / √u ≤ 3.4658 * √(L + 2.3672) := by
      have h1 : √A * (A - Vl) ≤ √(L + 2.3672 + ℓ) * (3.4658 + ℓ) :=
        mul_le_mul (Real.sqrt_le_sqrt hA1) hAV1 (by linarith) (Real.sqrt_nonneg _)
      have h2 := decay_M3b (L' := L + 2.3672) (by linarith) hℓ
      rw [hexp] at h2
      rw [div_le_iff₀ hsu]
      have h3 : √(L + 2.3672 + ℓ) * (3.4658 + ℓ) ≤ 3.4658 * √(L + 2.3672) * √u := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3.4658 + ℓ by linarith), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_sq (show (0 : ℝ) ≤ 3.4658 by norm_num), ← Real.sqrt_mul (by norm_num),
          ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    calc 0.612373 * (T ^ 2 * √T) / √u * (√A * (A - Vl))
        = 0.612373 * (T ^ 2 * √T) * (√A * (A - Vl) / √u) := by ring
      _ ≤ 0.612373 * (T ^ 2 * √T) * (3.4658 * √(L + 2.3672)) := by gcongr
      _ = _ := by ring
  -- piece 1b.
  have hP1b : 0.0019072 * (T ^ 2 * √T) * (√A * (A - Vl)) ≤
      0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) * (T ^ 2 * √T) := by
    have h2 : √A * (A - Vl) ≤ √(2 * L - 7.1106) * (L - 6.0119) :=
      mul_le_mul (Real.sqrt_le_sqrt hA2) hAV2 (by linarith) (Real.sqrt_nonneg _)
    have : 0 ≤ T ^ 2 * √T := by positivity
    nlinarith
  -- piece 2.
  have hP2 : √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) ≤
      0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) * (T ^ 2 * √T) := by
    have h0 : √(1 / (2 * (1 - T / 6 / Q2 T))) ≤ 0.70712 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; nlinarith
    have h1 := sqrt_add_inv_sqrt_mono hVl1 hVlL
    have hsV : 0 < √(V2 T : ℝ) := Real.sqrt_pos.2 hV0
    have h2 : T ^ 3 / √(V2 T) ≤ 1.73207 * (T ^ 2 * √T) := by
      rw [div_le_iff₀ hsV]
      have h3 : √(0.33333 * T) ≤ √(V2 T) := Real.sqrt_le_sqrt hV
      have h4 : √(0.33333 * T) = √0.33333 * √T := Real.sqrt_mul (by norm_num) T
      have h5 : 1 ≤ 1.73207 * √0.33333 := by
        have : 0.577347 ≤ √0.33333 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have : T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := by
        rw [h4]
        have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hss]; ring
        rw [this]
        have : 0 ≤ T ^ 2 * √T * √T := by positivity
        nlinarith
      calc T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := this
        _ ≤ _ := by gcongr
    have hpos : 0 ≤ √Vl + 1 / √Vl := by positivity
    calc √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T)
        = √(1 / (2 * (1 - T / 6 / Q2 T))) * (T ^ 3 / √(V2 T)) * (√Vl + 1 / √Vl) := by ring
      _ ≤ 0.70712 * (1.73207 * (T ^ 2 * √T)) * (√(L - 1.0986) + 1 / √(L - 1.0986)) := by
          gcongr
      _ = _ := by ring
  -- piece 3.
  have hP3 : √(T ^ 3) * √A * √(8 * |δ| * q) ≤ 0.02158 * √(2 * L - 7.1106) * (T ^ 2 * √T) := by
    have h1 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    have h2 : √(8 * |δ| * q) ≤ 0.02158 * T := by
      rw [Real.sqrt_le_left (by positivity), h8D']
      have : 8 * D ≤ 2792 * T := by linarith
      nlinarith
    rw [h1]
    calc T * √T * √A * √(8 * |δ| * q) ≤ T * √T * √(2 * L - 7.1106) * (0.02158 * T) := by
          gcongr
      _ = _ := by ring
  -- Assemble.
  have hsum : √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
      (2 / 3 * (A * √A - Vl * √Vl)) ≤
      0.612373 * (T ^ 2 * √T) / √u * (√A * (A - Vl)) + 0.0019072 * (T ^ 2 * √T) * (√A * (A - Vl)) := by
    calc _ ≤ (0.612373 * (T ^ 2 * √T) / √u + 0.0019072 * (T ^ 2 * √T)) * (√A * (A - Vl)) :=
          mul_le_mul hM hW hW0 (by positivity)
      _ = _ := by ring
  have hin0 : 0 ≤ √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
      (2 / 3 * (A * √A - Vl * √Vl)) +
      √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) +
      √(T ^ 3) * √A * √(8 * |δ| * q) := by positivity
  have hin : √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
      (2 / 3 * (A * √A - Vl * √Vl)) +
      √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) +
      √(T ^ 3) * √A * √(8 * |δ| * q) ≤
      (0.612373 * (3.4658 * √(L + 2.3672)) +
      0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) +
      0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
      0.02158 * √(2 * L - 7.1106)) * (T ^ 2 * √T) := by nlinarith
  calc 4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) *
        (√((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
          (2 / 3 * (A * √A - Vl * √Vl)) +
        √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) +
        √(T ^ 3) * √A * √(8 * |δ| * q)))
      ≤ 4 * (0.49075 * ((0.612373 * (3.4658 * √(L + 2.3672)) +
          0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) +
          0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
          0.02158 * √(2 * L - 7.1106)) * (T ^ 2 * √T))) := by gcongr
    _ = _ := by ring

end TernaryGoldbach.MinorArcs


