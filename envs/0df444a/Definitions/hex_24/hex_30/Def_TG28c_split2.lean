-- Prove2me | Definitions.hex_24.hex_30.Def_TG28c_split2
-- name    : TG28c_split2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T17:41:25.29027+00:00
-- url     : https://prove2.me/theorems/24303827-e37d-57eb-bbfd-8736d6d1612d
-- title:
--   Type I port chunk TG28c_split2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG28c_split2
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_c4.hex_f0.Def_TG28b2
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical

open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

set_option maxHeartbeats 4000000 in
theorem a1_M3_le {T : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) * (√((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 *
      (Real.log (2 * 8 * q) * √(Real.log (2 * 8 * q)) - Real.log (V2 T) * √(Real.log (V2 T)))) +
      T ^ 3 * (√(Real.log (V2 T)) + 1 / √(Real.log (V2 T))) / √(V2 T) +
      √(T ^ 3) * √(Real.log (2 * 8 * q)) * √(2 * 8 * q))) ≤
    4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(Real.log T + 0.9809)) +
      0.007143 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
      1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
      0.028572 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) := by
  obtain ⟨hqT, hxU, hq6⟩ := a1_facts hT hq hq16
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hV := V2_ge' hT
  have hVle := V2_le hT0
  have hV0 : (0 : ℝ) < V2 T := by linarith
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  have hss : √T * √T = T := Real.mul_self_sqrt hT0.le
  -- `u`, `ℓ`.
  set u := 6 * q / T with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hT0]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hqu : (q : ℝ) = T / 6 * u := by rw [hudef]; field_simp
  -- logs.
  set A := Real.log (2 * 8 * q) with hAdef
  set Vl := Real.log (V2 T) with hVldef
  have hVl1 : 1 ≤ Vl := by
    rw [hVldef, Real.le_log_iff_exp_le hV0]; linarith [Real.exp_one_lt_d9]
  have hVlL : Vl ≤ L - 1.0986 := by
    have := Real.log_le_log hV0 hVle
    rw [Real.log_div hT0.ne' (by norm_num)] at this; linarith [log3_ge]
  have hVA : Vl ≤ A := Real.log_le_log hV0 (by linarith)
  have hA1 : A ≤ L + 0.9809 + ℓ := by
    have : (2 : ℝ) * 8 * q = T * (8 / 3) * u := by rw [hqu]; ring
    rw [hAdef, this, Real.log_mul (by positivity) hu0.ne', Real.log_mul hT0.ne' (by norm_num)]
    linarith [log_8_3_le]
  have hA2 : A ≤ 2 * L - 7.1106 := by
    have h1 : (2 : ℝ) * 8 * q ≤ T ^ 2 / 1224.99 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
    push_cast at this; rw [hAdef, hLdef]; linarith [log_1224_ge]
  have hAV1 : A - Vl ≤ 2.0795 + ℓ := by
    have h1 : (2 : ℝ) * 8 * q / V2 T ≤ 8.0001 * u := by
      rw [div_le_iff₀ hV0, hqu]; nlinarith [mul_le_mul_of_nonneg_left hV hu0.le, mul_pos hu0 hT0]
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hV0.ne', Real.log_mul (by norm_num) hu0.ne'] at this
    rw [hAdef, hVldef, hℓdef]; linarith [log_8_le]
  have hAV2 : A - Vl ≤ L - 6.0119 := by
    have h1 : (2 : ℝ) * 8 * q / V2 T ≤ T / 408.32 := by
      rw [div_le_div_iff₀ hV0 (by norm_num)]
      have : 2 * 8 * (q : ℝ) * 1224.99 ≤ T ^ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hV hT0.le]
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hV0.ne', Real.log_div hT0.ne' (by norm_num)] at this
    rw [hAdef, hVldef, hLdef]; linarith [log_408326_ge]
  have hA0 : 0 ≤ A := by linarith
  -- `√κ`.
  have hκ := kap1_le_second hT
  have hsκ : √(kap1 (T ^ 3) (U2 T) (V2 T)) ≤ 0.49075 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  -- The four pieces.
  have hW : 2 / 3 * (A * √A - Vl * √Vl) ≤ √A * (A - Vl) :=
    three_halves_sub_le (by linarith) hVA
  have hM : √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) ≤ T ^ 3 / (4 * √q) + √q * (T * √T) := by
    have h1 : √((T ^ 3) ^ 2 / (16 * q)) = T ^ 3 / (4 * √q) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h2 : √(q * T ^ 3) = √q * (T * √T) := by
      rw [Real.sqrt_mul hq0.le, show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hT0.le]
    rw [← h1, ← h2]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ (T ^ 3) ^ 2 / (16 * q) by positivity),
      Real.sq_sqrt (show 0 ≤ (q : ℝ) * T ^ 3 by positivity),
      mul_nonneg (Real.sqrt_nonneg ((T ^ 3) ^ 2 / (16 * q))) (Real.sqrt_nonneg (q * T ^ 3))]
  -- piece 1a.
  have hP1a : T ^ 3 / (4 * √q) * (√A * (A - Vl)) ≤
      √6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) * (T ^ 2 * √T) := by
    have hsu : 0 < √u := Real.sqrt_pos.2 hu0
    have hsq : √(q : ℝ) = √(T / 6) * √u := by rw [hqu, Real.sqrt_mul (by positivity)]
    have hT6 : √(T / 6) = √T / √6 := Real.sqrt_div' _ (by norm_num)
    have hs6 : 0 < √(6 : ℝ) := by positivity
    have e : T ^ 3 / (4 * √q) = √6 / 4 * (T ^ 2 * √T) / √u := by
      rw [hsq, hT6]
      have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hss]; ring
      rw [this]; field_simp
    rw [e]
    have hk : √A * (A - Vl) / √u ≤ √1.03 * 2.0795 * √(L + 0.9809) := by
      have h1 : √A * (A - Vl) ≤ √(L + 0.9809 + ℓ) * (2.0795 + ℓ) :=
        mul_le_mul (Real.sqrt_le_sqrt hA1) hAV1 (by linarith) (Real.sqrt_nonneg _)
      have h2 := decay_M3 (L' := L + 0.9809) (by linarith) hℓ
      rw [hexp] at h2
      rw [div_le_iff₀ hsu]
      have h3 : √(L + 0.9809 + ℓ) * (2.0795 + ℓ) ≤ √1.03 * 2.0795 * √(L + 0.9809) * √u := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2.0795 + ℓ by linarith), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_sq (show (0 : ℝ) ≤ 2.0795 by norm_num), ← Real.sqrt_mul (by norm_num),
          ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    calc √6 / 4 * (T ^ 2 * √T) / √u * (√A * (A - Vl))
        = √6 / 4 * (T ^ 2 * √T) * (√A * (A - Vl) / √u) := by ring
      _ ≤ √6 / 4 * (T ^ 2 * √T) * (√1.03 * 2.0795 * √(L + 0.9809)) := by gcongr
      _ = _ := by ring
  -- piece 1b.
  have hP1b : √q * (T * √T) * (√A * (A - Vl)) ≤
      0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) * (T ^ 2 * √T) := by
    have h1 : √(q : ℝ) ≤ 0.007143 * T := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg T]
    have h2 : √A * (A - Vl) ≤ √(2 * L - 7.1106) * (L - 6.0119) :=
      mul_le_mul (Real.sqrt_le_sqrt hA2) hAV2 (by linarith) (Real.sqrt_nonneg _)
    calc √q * (T * √T) * (√A * (A - Vl))
        ≤ 0.007143 * T * (T * √T) * (√(2 * L - 7.1106) * (L - 6.0119)) := by
          gcongr
      _ = _ := by ring
  -- piece 2.
  have hP2 : T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) ≤
      1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) * (T ^ 2 * √T) := by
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
    calc T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) = T ^ 3 / √(V2 T) * (√Vl + 1 / √Vl) := by ring
      _ ≤ 1.73207 * (T ^ 2 * √T) * (√(L - 1.0986) + 1 / √(L - 1.0986)) :=
          mul_le_mul h2 h1 hpos (by positivity)
      _ = _ := by ring
  -- piece 3.
  have hP3 : √(T ^ 3) * √A * √(2 * 8 * q) ≤ 0.028572 * √(2 * L - 7.1106) * (T ^ 2 * √T) := by
    have h1 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    have h2 : √(2 * 8 * (q : ℝ)) ≤ 0.028572 * T := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg T]
    rw [h1]
    calc T * √T * √A * √(2 * 8 * q) ≤ T * √T * √(2 * L - 7.1106) * (0.028572 * T) := by
          gcongr
      _ = _ := by ring
  -- Assemble.
  have hW0 : 0 ≤ 2 / 3 * (A * √A - Vl * √Vl) := by
    have := Real.sqrt_le_sqrt hVA
    have : 0 ≤ √Vl := Real.sqrt_nonneg _
    nlinarith
  have hsum : √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) ≤
      T ^ 3 / (4 * √q) * (√A * (A - Vl)) + √q * (T * √T) * (√A * (A - Vl)) := by
    calc √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl))
        ≤ (T ^ 3 / (4 * √q) + √q * (T * √T)) * (√A * (A - Vl)) :=
          mul_le_mul hM hW hW0 (by positivity)
      _ = _ := by ring
  have hin : √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) +
      T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) + √(T ^ 3) * √A * √(2 * 8 * q) ≤
      (√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
      0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
      1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
      0.028572 * √(2 * L - 7.1106)) * (T ^ 2 * √T) := by
    nlinarith
  have hin0 : 0 ≤ √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) +
      T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) + √(T ^ 3) * √A * √(2 * 8 * q) := by positivity
  calc 4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) *
        (√((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) +
          T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) + √(T ^ 3) * √A * √(2 * 8 * q)))
      ≤ 4 * (0.49075 * ((√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
          0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
          1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
          0.028572 * √(2 * L - 7.1106)) * (T ^ 2 * √T))) := by
        gcongr
    _ = _ := by ring

/-- `|2α - a/q - k| ≤ 1/(qQ)` from `Approx2`. -/
theorem approx2_abs {α x δ Q : ℝ} {a : ℤ} {q : ℕ} (_hx : 0 < x) (h : Approx2 α x δ a q Q) :
    ∃ k : ℤ, |2 * α - a / q - k| ≤ 1 / (q * Q) := by
  obtain ⟨-, -, ⟨k, hk⟩, hδ, -⟩ := h
  exact ⟨k, by rw [show 2 * α - a / q - k = δ / x by rw [hk]; ring]; exact hδ⟩

/-- **Case (a1) of the second choice**: `T/6 < q`, `16q ≤ x/U`:
`|S_{II}| ≤ (√(12 F₀ X₀ B₀) + SEC(L)) T^{5/2}`. -/
theorem typeII_a1 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q) (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖typeII α (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) + a1SEC (Real.log T)) *
        (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨k, hα⟩ := approx2_abs (by positivity) h
  have hV := V2_le hT0
  have he := Real.exp_one_lt_d9
  have key := typeII_638 (θ := 8) h.1 h.2.1 hα (by positivity) (one_le_U2 hT) (V2_ge_2e6 hT)
    (Q2_ge hT) (by linarith) (by linarith) (by linarith)
  have h1 := a1_M1_le hT hq hq16
  have h2 := a1_M2_le hT hq hq16
  have h3 := a1_M3_le hT hq hq16
  have h4 := a1_M4_le hT
  refine key.trans ?_
  have e : (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) +
      a1SEC (Real.log T)) * (T ^ 2 * √T) =
      √(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) * (T ^ 2 * √T) +
      4 * √(0.24083 * a1F2 (Real.log T) / 2) * (0.057144 + 0.13418 * √(2 * Real.log T)) *
        (T ^ 2 * √T) +
      4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(Real.log T + 0.9809)) +
        0.007143 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
        1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
        0.028572 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) +
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) * (T ^ 2 * √T) := by
    unfold a1SEC; ring
  rw [e]
  linarith

end TernaryGoldbach.MinorArcs


