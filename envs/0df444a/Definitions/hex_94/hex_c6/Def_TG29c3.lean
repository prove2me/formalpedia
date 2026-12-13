-- Prove2me | Definitions.hex_94.hex_c6.Def_TG29c3
-- name    : TG29c3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:33:40.298559+00:00
-- url     : https://prove2.me/theorems/94c6326c-062d-50b1-9ba7-b334185d1785
-- title:
--   Type I port chunk TG29c3
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG29c3
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_d6.hex_41.Def_TG28e2
import Definitions.hex_a1.hex_41.Def_TG28_split
import Definitions.hex_4a.hex_9c.Def_TG19
import Definitions.hex_2d.hex_db.Def_TG29c2

import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real
namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
theorem b_M1_le {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * T ^ 3 * √(2 / |δ| / (2 * Nat.totient q)) *
      √((Real.log (T ^ 3 / (U2 T * (8 * |δ| * q))) +
        Real.log (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4) *
          (Real.log (Real.log (T ^ 3 / U2 T / (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4))) -
            Real.log (Real.log (8 * |δ| * q / (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4))))) *
        (0.15107 * Real.log (T ^ 3 / (U2 T * (8 * |δ| * q))) + 0.0231 +
          2 * zeta3 * √(T ^ 3 / (8 * |δ| * q)) / U2 T)) ≤
    √(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) * (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  obtain ⟨he1, he2⟩ := eps1_bounds hT
  have hT0 : 0 < T := by linarith
  have hU := U2_ge' hT
  have hU0 : (0 : ℝ) < U2 T := by linarith
  have hxU := xU2_le hT
  have hq1 : 1 ≤ q := h.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  have hδ0 : 0 < |δ| := by
    by_contra hh; push Not at hh
    have : |δ| * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hq0.le
    linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  set ε := T ^ 3 / (2 * U2 T * Q2 T) with hεdef
  set D := |δ| * q with hDdef
  have hD0 : 0 < D := by linarith
  -- `u = 3D/4T ≥ 1`.
  set u := 3 * D / (4 * T) with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ (by positivity)]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hDu : D = 4 * T / 3 * u := by rw [hudef]; field_simp
  -- `8D ≤ x/U`.
  have h8D : 8 * D ≤ T ^ 3 / U2 T := by
    have : 8 * D ≤ 2792 * T := by linarith
    have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [xU2_ge hT]
  have h8D' : 8 * |δ| * q = 8 * D := by rw [hDdef]; ring
  -- `Λ`.
  set Λ := Real.log (T ^ 3 / (U2 T * (8 * |δ| * q)))
  have hΛ0 : 0 ≤ Λ := by
    apply Real.log_nonneg
    rw [h8D', le_div_iff₀ (by positivity), one_mul]
    rw [le_div_iff₀ hU0] at h8D; linarith
  have hΛ : Λ ≤ L - 9.4778 - ℓ := by
    have h1 : T ^ 3 / (U2 T * (8 * |δ| * q)) ≤ T / (13066.56 * u) := by
      rw [h8D', div_le_div_iff₀ (by positivity) (by positivity), hDu]
      have : 13066.56 * T ^ 2 * u ≤ U2 T * (8 * (4 * T / 3 * u)) := by
        have := mul_le_mul_of_nonneg_right hU (by positivity : (0 : ℝ) ≤ 8 * (4 * T / 3 * u))
        nlinarith
      have hT3 : T ^ 3 = T * T ^ 2 := by ring
      rw [hT3]; nlinarith [mul_le_mul_of_nonneg_left this hT0.le]
    have h2 : Real.log (T / (13066.56 * u)) = L - Real.log 13066.56 - ℓ := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']; ring
    have : Λ ≤ Real.log (T / (13066.56 * u)) := Real.log_le_log (by positivity) h1
    linarith [log_13066_ge]
  -- `c`.
  set c := D * (1 + ε) / 4 with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; nlinarith
  have hcup : c ≤ T * u / 2.6259 := by
    rw [hcdef, hDu, le_div_iff₀ (by norm_num)]; nlinarith [mul_pos hT0 hu0]
  have hclo : 0.380816 * (T * u) ≤ c := by rw [hcdef, hDu]; nlinarith [mul_pos hT0 hu0]
  have hlc : Real.log c ≤ L + ℓ - 0.9654 := by
    have := Real.log_le_log (by linarith) hcup
    rw [Real.log_div (show T * u ≠ 0 by positivity) (show (2.6259 : ℝ) ≠ 0 by norm_num),
      Real.log_mul hT0.ne' hu0.ne'] at this
    linarith [log_2_6259_ge]
  have hlc0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hinU : T ^ 3 / U2 T / c ≤ T / (466.49 * u) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 466.49 * T ^ 2 * u ≤ U2 T * c := by
      have h1 := mul_le_mul hU hclo (by positivity) (by positivity)
      nlinarith [mul_pos hT0 hu0]
    have hT3 : T ^ 3 = T * T ^ 2 := by ring
    rw [hT3]; nlinarith [mul_le_mul_of_nonneg_left this hT0.le]
  have hlin : Real.log (T ^ 3 / U2 T / c) ≤ L - 6.1452 := by
    have h1 := Real.log_le_log (by positivity) hinU
    have h2 : Real.log (T / (466.49 * u)) = L - Real.log 466.49 - ℓ := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']; ring
    linarith [log_466_ge]
  have h8c : 8 * |δ| * q / c = 32 / (1 + ε) := by rw [h8D', hcdef]; field_simp; ring
  have h8c' : 28.0099 ≤ 8 * |δ| * q / c := by
    rw [h8c, le_div_iff₀ (by linarith)]; nlinarith
  have hll8 : 1.2037 ≤ Real.log (Real.log (8 * |δ| * q / c)) := by
    have h1 : 3.3325 ≤ Real.log (8 * |δ| * q / c) :=
      log_28_ge.trans (Real.log_le_log (by norm_num) h8c')
    exact log_3_3325_ge.trans (Real.log_le_log (by norm_num) h1)
  have hcin : 8 * |δ| * q / c ≤ T ^ 3 / U2 T / c :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hbr0 : 0 ≤ Real.log (Real.log (T ^ 3 / U2 T / c)) - Real.log (Real.log (8 * |δ| * q / c)) := by
    have h1 : 0 < Real.log (8 * |δ| * q / c) := Real.log_pos (by linarith)
    exact sub_nonneg.2 (Real.log_le_log h1 (Real.log_le_log (by linarith) hcin))
  have hbr : Real.log (Real.log (T ^ 3 / U2 T / c)) - Real.log (Real.log (8 * |δ| * q / c)) ≤
      bG L := by
    have h1 : 0 < Real.log (T ^ 3 / U2 T / c) :=
      Real.log_pos (by linarith)
    have := Real.log_le_log h1 hlin
    unfold bG; linarith
  have hG0 : 0 ≤ bG L := hbr0.trans hbr
  set Φ := Real.log c * (Real.log (Real.log (T ^ 3 / U2 T / c)) -
    Real.log (Real.log (8 * |δ| * q / c)))
  have hΦ0 : 0 ≤ Φ := mul_nonneg hlc0 hbr0
  have hΦ : Φ ≤ (L - 0.9654 + ℓ) * bG L := mul_le_mul (by linarith) hbr hbr0 (by linarith)
  have hX0def : bX0 L = (L - 9.4778) + (L - 0.9654) * bG L := rfl
  have hX : Λ + Φ ≤ bX0 L + bG L * ℓ := by rw [hX0def]; nlinarith
  have hX0G : 14 * bG L ≤ bX0 L := by rw [hX0def]; nlinarith
  have hX0 : 0 ≤ bX0 L := by linarith
  -- `B`.
  have hz := zeta3_le
  have hz0 := zeta3_nonneg
  have hBz : 2 * zeta3 * √(T ^ 3 / (8 * |δ| * q)) / U2 T ≤ 0.0135 := by
    have h1 : √(T ^ 3 / (8 * |δ| * q)) ≤ 0.30619 * T := by
      rw [Real.sqrt_le_left (by positivity), h8D', div_le_iff₀ (by positivity)]
      have hT3 : T ^ 3 = T * T ^ 2 := by ring
      rw [hT3]; nlinarith [mul_pos hT0 (mul_pos hT0 hT0)]
    rw [div_le_iff₀ hU0]
    have := mul_le_mul hz h1 (Real.sqrt_nonneg _) (by norm_num)
    nlinarith
  set B := 0.15107 * Λ + 0.0231 + 2 * zeta3 * √(T ^ 3 / (8 * |δ| * q)) / U2 T
  have hB0def : bB0 L = 0.15107 * (L - 9.4778) + 0.0366 := rfl
  have hB0 : 0 ≤ B := by simp only [B]; positivity
  have hB : B ≤ bB0 L := by simp only [B]; rw [hB0def]; nlinarith
  have hBB0 : 0 ≤ bB0 L := hB0.trans hB
  -- `F`.
  have hF := div_totient_le_F0 hq1 hT hq
  have hF0 : 0 ≤ a1F0 L := le_trans (by positivity) hF
  -- Assemble.
  have hdec : bX0 L + bG L * ℓ ≤ bX0 L * u := by
    rw [← hexp]
    have := Real.add_one_le_exp ℓ
    nlinarith
  have hkey : 16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B) ≤
      12 * a1F0 L * bX0 L * bB0 L / T := by
    have h2 : ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) ≤ a1F0 L * (bX0 L * u) * bB0 L := by
      have h3 : (Λ + Φ) * B ≤ (bX0 L * u) * bB0 L :=
        mul_le_mul (hX.trans hdec) hB hB0 (by positivity)
      calc ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) ≤ a1F0 L * ((bX0 L * u) * bB0 L) :=
            mul_le_mul hF h3 (mul_nonneg (by linarith) hB0) hF0
        _ = _ := by ring
    calc 16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B)
        = 16 * (((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B)) / D := by rw [hDdef]; field_simp
      _ ≤ 16 * (a1F0 L * (bX0 L * u) * bB0 L) / D := by gcongr
      _ = 12 * a1F0 L * bX0 L * bB0 L / T := by rw [hDu]; field_simp; ring
  have e1 : 4 * T ^ 3 * √(2 / |δ| / (2 * Nat.totient q)) * √((Λ + Φ) * B) =
      T ^ 3 * √(16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B)) := by
    have e0 : 2 / |δ| / (2 * Nat.totient q) = 1 / (|δ| * Nat.totient q) := by field_simp
    rw [e0, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 16 * (1 / (|δ| * Nat.totient q)))
      ((Λ + Φ) * B), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) (1 / (|δ| * Nat.totient q)),
      show √(16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [e1]
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  calc T ^ 3 * √(16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B))
      ≤ T ^ 3 * √(12 * a1F0 L * bX0 L * bB0 L / T) := by gcongr
    _ = √(12 * a1F0 L * bX0 L * bB0 L) * (T ^ 2 * √T) := by
        rw [Real.sqrt_div' _ hT0.le]
        have : T ^ 3 = T ^ 2 * √T * √T := by rw [mul_assoc, Real.mul_self_sqrt hT0.le]; ring
        rw [this]; field_simp

end TernaryGoldbach.MinorArcs


