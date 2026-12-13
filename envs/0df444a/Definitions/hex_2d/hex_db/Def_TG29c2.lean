-- Prove2me | Definitions.hex_2d.hex_db.Def_TG29c2
-- name    : TG29c2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:28:01.135296+00:00
-- url     : https://prove2.me/theorems/2ddbf1fe-9d2f-5b2d-9b58-e31e8750109f
-- title:
--   Type I port chunk TG29c2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG29c2
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_d6.hex_41.Def_TG28e2
import Definitions.hex_a1.hex_41.Def_TG28_split
import Definitions.hex_4a.hex_9c.Def_TG19
import Definitions.hex_1c.hex_ea.Def_TG29c1

import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real
namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
/-- `q/φ(q) ≤ F₀(L)` for `q ≤ T/6`. -/
theorem div_totient_le_F0 {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 6e6 ≤ T) (hqT : (q : ℝ) ≤ T / 6) :
    (q : ℝ) / Nat.totient q ≤ a1F0 (Real.log T) := by
  have hT0 : 0 < T := by linarith
  have h1 := Prelim.div_totient_lt hq (by linarith) hqT
  have hl : 13.81 ≤ Real.log (T / 6) := log_1e6_ge.trans (Real.log_le_log (by norm_num) (by linarith))
  have hll : 2.625 ≤ Real.log (Real.log (T / 6)) :=
    log_1381_ge.trans (Real.log_le_log (by norm_num) hl)
  have hg := exp_gamma_le_sharp
  have h2 : 2.50637 / Real.log (Real.log (T / 6)) ≤ 0.9549 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : rexp eulerMascheroniConstant * Real.log (Real.log (T / 6)) ≤
      1.7882 * Real.log (Real.log (T / 6)) := mul_le_mul_of_nonneg_right hg (by linarith)
  have h4 : Real.log (Real.log (T / 6)) ≤ Real.log (Real.log T - 1.7917) := by
    rw [Real.log_div hT0.ne' (by norm_num)] at hl ⊢
    exact Real.log_le_log (by linarith) (by linarith [log6_ge])
  unfold a1F0; linarith

/-- `(c + ℓ)²(L'' + ℓ) ≤ c² L'' e^ℓ` for `c = 3.4658`, `L'' ≥ 17`. -/
theorem decay_M3b {L' ℓ : ℝ} (hL : 17 ≤ L') (hℓ : 0 ≤ ℓ) :
    (3.4658 + ℓ) ^ 2 * (L' + ℓ) ≤ 3.4658 ^ 2 * L' * rexp ℓ := by
  have he := Real.sum_le_exp_of_nonneg hℓ 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have h3 : 0 ≤ ℓ ^ 3 := by positivity
  have h2 : 0 ≤ ℓ ^ 2 := by positivity
  have hL0 : 0 ≤ L' := by linarith
  nlinarith [mul_nonneg hL0 hℓ, mul_nonneg hL0 h2, mul_nonneg hL0 h3, mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ) ≤ 3.4658 ^ 2 * L')]

/-- Common facts for case (b): `4T/3 < |δ|q ≤ 349T`. -/
theorem b_facts {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * T / 3 < |δ| * q ∧ |δ| * q ≤ 349 * T := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hq1, -, -, hδQ, -⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  refine ⟨by linarith, ?_⟩
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < T ^ 3), div_le_div_iff₀ (by positivity)
    (by unfold Q2; positivity), one_mul] at hδQ
  unfold Q2 at hδQ
  have : |δ| * q * T ^ 2 ≤ 349 * T * T ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- `ε₁ = x/2UQ₀ ∈ [0.142448, 0.142451]`. -/
theorem eps1_bounds {T : ℝ} (hT : 6e6 ≤ T) :
    0.142448 ≤ T ^ 3 / (2 * U2 T * Q2 T) ∧ T ^ 3 / (2 * U2 T * Q2 T) ≤ 0.142451 := by
  have hT0 : 0 < T := by linarith
  have hU := U2_le hT0
  have hU' := U2_ge' hT
  have hU0 := U2_pos hT
  have e : T ^ 3 / (2 * U2 T * Q2 T) = 349 * T / (2 * U2 T) := by unfold Q2; field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end TernaryGoldbach.MinorArcs


