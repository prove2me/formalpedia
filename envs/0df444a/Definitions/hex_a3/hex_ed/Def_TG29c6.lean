-- Prove2me | Definitions.hex_a3.hex_ed.Def_TG29c6
-- name    : TG29c6
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:52:31.257657+00:00
-- url     : https://prove2.me/theorems/a3edf30f-866e-575d-95d2-01b37065ad2b
-- title:
--   Type I port chunk TG29c6
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG29c6
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_d6.hex_41.Def_TG28e2
import Definitions.hex_a1.hex_41.Def_TG28_split
import Definitions.hex_4a.hex_9c.Def_TG19
import Definitions.hex_72.hex_28.Def_TG29c5

import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real
namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
/-- **Case (b) of the second choice**: `q ≤ T/6`, `|δ| > 8`, `|δ|q > 8T/6`:
`|S_{II}| ≤ (√(12 F₀ X₀ᵇ B₀ᵇ) + SECᵇ(L)) T^{5/2}`. -/
theorem typeII_b {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδ8 : 8 < |δ|)
    (hδq : 8 * (T / 6) < |δ| * q) :
    ‖typeII α (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) + bSEC (Real.log T)) *
        (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  obtain ⟨he1, he2⟩ := eps1_bounds hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hq1, hcop, ⟨k, h2α⟩, hδQ, hqQ⟩ := h
  have hQ0 : 0 < Q2 T := by unfold Q2; positivity
  have he := Real.exp_one_lt_d9
  have hxU := xU2_ge hT
  have hρ1 : T / 6 / Q2 T < 1 := by
    unfold Q2; rw [div_lt_one (by positivity)]; nlinarith
  have hqρ : (q : ℝ) ≤ T / 6 / Q2 T * Q2 T := by rw [div_mul_cancel₀ _ hQ0.ne']; exact hq
  have hδq0 : 0 < |δ| * q := by linarith
  have key := typeII_641 (θ := 8) (ρ := T / 6 / Q2 T) (U := U2 T) (V := V2 T) hq1 hcop h2α hδQ hδ8.le (by positivity)
    (x_le_Q2_sq hT) hρ1 hqρ (one_le_U2 hT) (by linarith [V2_ge_2e6 hT])
    (by have := V2_le hT0; nlinarith)
    (by
      have : 8 * |δ| * q ≤ 2792 * T := by nlinarith
      have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
      nlinarith)
    (by
      have h1 : (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4 * rexp 1 ≤ 8 := by nlinarith [Real.exp_pos 1]
      have h2 := mul_le_mul_of_nonneg_left h1 hδq0.le
      have e : |δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4 * rexp 1 =
          |δ| * q * ((1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4 * rexp 1) := by ring
      rw [e]; linarith)
  have hh : Approx2 α (T ^ 3) δ a q (Q2 T) := ⟨hq1, hcop, ⟨k, h2α⟩, hδQ, hqQ⟩
  have h1 := b_M1_le hT hh hq hδq
  have h2 := b_M2_le hT hh hq hδq
  have h3 := b_M3_le hT hh hq hδq
  have h4 := a1_M4_le hT
  simp only at key
  refine key.trans ?_
  have e : (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) +
      bSEC (Real.log T)) * (T ^ 2 * √T) =
      √(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) * (T ^ 2 * √T) +
      4 * √(0.24083 * a1F0 (Real.log T) / 2) * (0.057144 + 0.0848 * √(Real.log T + 4.603)) *
        (T ^ 2 * √T) +
      4 * (0.49075 * (0.612373 * (3.4658 * √(Real.log T + 2.3672)) +
        0.0019072 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
        0.70712 * 1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
        0.02158 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) +
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) * (T ^ 2 * √T) := by
    unfold bSEC; ring
  rw [e]
  linarith


end TernaryGoldbach.MinorArcs


