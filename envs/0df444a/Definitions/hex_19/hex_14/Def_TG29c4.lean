-- Prove2me | Definitions.hex_19.hex_14.Def_TG29c4
-- name    : TG29c4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:36:53.25562+00:00
-- url     : https://prove2.me/theorems/1914ba33-4a5d-57f0-94a9-4298ec7b8dc7
-- title:
--   Type I port chunk TG29c4
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG29c4
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_d6.hex_41.Def_TG28e2
import Definitions.hex_a1.hex_41.Def_TG28_split
import Definitions.hex_4a.hex_9c.Def_TG19
import Definitions.hex_94.hex_c6.Def_TG29c3

import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real
namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
theorem b_M2_le {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) *
      (2 * √(T ^ 3 / U2 T) + √(Real.log (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4)) *
        (2 * rexp 1 * √(|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4) +
          4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T /
            (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4))))) ≤
    4 * √(0.24083 * a1F0 (Real.log T) / 2) * (0.057144 + 0.0848 * √(Real.log T + 4.603)) *
      (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  obtain ⟨he1, he2⟩ := eps1_bounds hT
  have hT0 : 0 < T := by linarith
  have hU0 := U2_pos hT
  have hxU := xU2_le hT
  have hq1 : 1 ≤ q := h.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  set L := Real.log T
  have hL := fifteen_six_le_log hT
  have hsT := sqrt_ge_2449 hT
  have hκ := kap1_le_second hT
  have hκ0 : 0 ≤ kap1 (T ^ 3) (U2 T) (V2 T) := by unfold kap1; have := zeta3_nonneg; positivity
  have hF := div_totient_le_F0 hq1 hT hq
  have hF0 : 0 ≤ a1F0 L := le_trans (by positivity) hF
  set ε := T ^ 3 / (2 * U2 T * Q2 T)
  set D := |δ| * q
  have hD0 : 0 < D := by linarith
  set c := D * (1 + ε) / 4 with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; nlinarith
  have hcup : c ≤ 99.68 * T := by rw [hcdef]; nlinarith
  -- first factor.
  have hA : √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) ≤
      √(0.24083 * a1F0 L / 2) * (T * √T) := by
    have e : kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q) =
        kap1 (T ^ 3) (U2 T) (V2 T) * ((q : ℝ) / Nat.totient q) / 2 * T ^ 3 := by field_simp
    rw [e, Real.sqrt_mul (by positivity)]
    have hT3 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    rw [hT3]; gcongr
  -- second factor.
  have hB1 : 2 * √(T ^ 3 / U2 T) ≤ 0.057144 * T := by
    have : √(T ^ 3 / U2 T) ≤ 0.028572 * T := by
      rw [Real.sqrt_le_left (by positivity)]
      have : T ^ 2 / 1224.99 ≤ (0.028572 * T) ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
      linarith
    linarith
  have hB2 : √(Real.log c) ≤ √(L + 4.603) := by
    apply Real.sqrt_le_sqrt
    have := Real.log_le_log (by linarith) hcup
    rw [Real.log_mul (by norm_num) hT0.ne'] at this
    linarith [log_99_le]
  have hB3 : 2 * rexp 1 * √c ≤ 0.02217 * T := by
    have h1 : √c ≤ 9.9841 * √T := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hT0.le]; nlinarith
    have he := Real.exp_one_lt_d9
    have h2 : √T * √T = T := Real.mul_self_sqrt hT0.le
    have : 0 ≤ √c := Real.sqrt_nonneg _
    nlinarith
  have h8c : 28.0099 ≤ 8 * D / c := by
    rw [hcdef, show 8 * D / (D * (1 + ε) / 4) = 32 / (1 + ε) by field_simp; ring,
      le_div_iff₀ (by linarith)]; nlinarith
  have h8D : 8 * D ≤ T ^ 3 / U2 T := by
    have : 8 * D ≤ 2792 * T := by linarith
    have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [xU2_ge hT]
  have hlin0 : 3.3325 ≤ Real.log (T ^ 3 / U2 T / c) :=
    log_28_ge.trans (Real.log_le_log (by norm_num) (h8c.trans
      (div_le_div_of_nonneg_right h8D (by linarith))))
  have hB4 : 4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c)) ≤ 0.06263 * T := by
    have : √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c)) ≤ 0.015657 * T := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
      have : T ^ 3 / U2 T ≤ (0.015657 * T) ^ 2 * 3.3325 := by
        have : T ^ 2 / 1224.99 ≤ (0.015657 * T) ^ 2 * 3.3325 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
        linarith
      nlinarith [sq_nonneg (0.015657 * T)]
    linarith
  have hsum : 2 * √(T ^ 3 / U2 T) + √(Real.log c) * (2 * rexp 1 * √c +
      4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c))) ≤
      (0.057144 + 0.0848 * √(L + 4.603)) * T := by
    have h1 : √(Real.log c) * (2 * rexp 1 * √c + 4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c))) ≤
        √(L + 4.603) * (0.0848 * T) :=
      mul_le_mul hB2 (by linarith) (by positivity) (Real.sqrt_nonneg _)
    nlinarith
  calc 4 * √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) *
        (2 * √(T ^ 3 / U2 T) + √(Real.log c) * (2 * rexp 1 * √c +
          4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c))))
      ≤ 4 * (√(0.24083 * a1F0 L / 2) * (T * √T)) * ((0.057144 + 0.0848 * √(L + 4.603)) * T) := by
        gcongr
    _ = _ := by ring

end TernaryGoldbach.MinorArcs


