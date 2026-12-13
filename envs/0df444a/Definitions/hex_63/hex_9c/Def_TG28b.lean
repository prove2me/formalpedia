-- Prove2me | Definitions.hex_63.hex_9c.Def_TG28b
-- name    : TG28b
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T03:10:39.764608+00:00
-- url     : https://prove2.me/theorems/639c3a3e-6fc5-5333-ba22-6ff846a9b4ef
-- title:
--   Type I port chunk TG28b
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG28b
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_4c.hex_30.Def_TG28a
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/SecondTypeIIa.lean ====

/-!
# Type II for `q > y` at the second parameters: reduction to functions of `L = log T`

Case (a1) of [H, §6.3.2]: `T/6 < q`, `16q ≤ x/U` (our `θ = 8`), via `typeII_638`. With
`u = 6q/T ≥ 1`, `ℓ = log u`, every term is bounded by its value at `u = 1` (up to a factor
`1.03` in one place) times `T^{5/2}`:
`|S_{II}| ≤ (√(12 F₀ X₀ B₀) + SEC(L)) T^{5/2}` (`typeII_a1`), where
`F₀ = 1.7882 log(L - 1.7917) + 0.9549` bounds `q/φ(q)` (Lemma C.2.2, `e^γ ≤ 1.7882`),
`X₀ = (L - 8.09) + (L - 1.0986)(log(L - 6.0119) - 0.732)` bounds `log(x/UW₀) + Φ` and
`B₀ = 0.15107(L - 8.09) + 0.0501` bounds `κ₆/4 · log(x/UW₀) + κ₀ζ³-term`.
-/

open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

/-! ### Numerical constants -/

theorem log6_ge : (1.7917 : ℝ) ≤ Real.log 6 := by
  have := le_log_num (z := 6) 1 0.7917 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log3_ge : (1.0986 : ℝ) ≤ Real.log 3 := by
  have := le_log_num (z := 3) 1 0.0986 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log3_le : Real.log 3 ≤ 1.0987 := by
  have := log_le_num (z := 3) 1 0.0987 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_3266_ge : (8.09 : ℝ) ≤ Real.log 3266.64 := by
  have := le_log_num (z := 3266.64) 8 0.09 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_408_ge : (6.0119 : ℝ) ≤ Real.log 408.33 := by
  have := le_log_num (z := 408.33) 6 0.0119 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_1224_ge : (7.1106 : ℝ) ≤ Real.log 1224.99 := by
  have := le_log_num (z := 1224.99) 7 0.1106 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_408326_ge : (6.0119 : ℝ) ≤ Real.log 408.32 := by
  have := le_log_num (z := 408.32) 6 0.0119 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log8_le : Real.log 8 ≤ 2.0795 := by
  have := log_le_num (z := 8) 2 0.0795 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_8_3_le : Real.log (8 / 3) ≤ 0.9809 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log8_le, log3_ge]

theorem log_8_le : Real.log 8.0001 ≤ 2.0795 := by
  have := log_le_num (z := 8.0001) 2 0.0795 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log8_ge : (2.0794 : ℝ) ≤ Real.log 8 := by
  have := le_log_num (z := 8) 2 0.0794 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem loglog8_ge : (0.732 : ℝ) ≤ Real.log (Real.log 8) := by
  have h := log8_ge
  have h2 : (0.732 : ℝ) ≤ Real.log 2.0794 := by
    have := le_log_num (z := 2.0794) 0 0.732 (by norm_num) (by norm_num) (by norm_num [taylor6])
    norm_num at this ⊢; linarith
  exact h2.trans (Real.log_le_log (by norm_num) h)

theorem log_1e6_ge : (13.81 : ℝ) ≤ Real.log 1e6 := by
  have := le_log_num (z := 1e6) 13 0.81 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_1381_ge : (2.625 : ℝ) ≤ Real.log 13.81 := by
  have := le_log_num (z := 13.81) 2 0.625 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem pi_two_div_sq_le : 2 / π ^ 2 ≤ 0.2026425 := by
  have := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-! ### `κ₁` and simple parameter facts -/

/-- `κ₁ ≤ 0.24083` at the second parameters. -/
theorem kap1_le_second {T : ℝ} (hT : 6e6 ≤ T) : kap1 (T ^ 3) (U2 T) (V2 T) ≤ 0.24083 := by
  have hT0 : 0 < T := by linarith
  have hU := U2_ge' hT
  have hV := V2_ge' hT
  have hz := zeta3_le
  have hz0 := zeta3_nonneg
  have h1 : √(T ^ 3 / V2 T) ≤ 1.73207 * T := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
    have : T ^ 3 = T * T ^ 2 := by ring
    nlinarith [sq_nonneg T]
  have h2 : zeta3 * √(T ^ 3 / V2 T) / U2 T ≤ 27 * (1.73207 * T) / (1224.99 * T) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := mul_le_mul hz h1 (Real.sqrt_nonneg _) (by norm_num)
    have : 0 ≤ zeta3 * √(T ^ 3 / V2 T) := by positivity
    nlinarith
  have h3 : 27 * (1.73207 * T) / (1224.99 * T) ≤ 0.0381766 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold kap1
  have := pi_two_div_sq_le
  linarith

/-! ### The `ℓ = log(6q/T)` lemmas -/

/-- `(F₀ + 0.1296 ℓ)(X₀ + G ℓ) ≤ F₀ X₀ e^ℓ` for `F₀ ≥ 1`, `X₀ ≥ 14 G`, `G, ℓ ≥ 0`. -/
theorem decay_FX {F₀ X₀ G ℓ : ℝ} (hF : 1 ≤ F₀) (hX : 14 * G ≤ X₀) (hG : 0 ≤ G) (hℓ : 0 ≤ ℓ) :
    (F₀ + 0.1296 * ℓ) * (X₀ + G * ℓ) ≤ F₀ * X₀ * rexp ℓ := by
  have he := Real.quadratic_le_exp_of_nonneg hℓ
  have hX0 : 0 ≤ X₀ := by linarith
  have h1 : F₀ + 0.1296 * ℓ ≤ F₀ * (1 + 0.1296 * ℓ) := by nlinarith
  have h2 : X₀ + G * ℓ ≤ X₀ * (1 + ℓ / 14) := by nlinarith
  calc (F₀ + 0.1296 * ℓ) * (X₀ + G * ℓ) ≤ F₀ * (1 + 0.1296 * ℓ) * (X₀ * (1 + ℓ / 14)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = F₀ * X₀ * ((1 + 0.1296 * ℓ) * (1 + ℓ / 14)) := by ring
    _ ≤ F₀ * X₀ * rexp ℓ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg hℓ hℓ]

/-- `(c + ℓ)²(L' + ℓ) ≤ 1.03 c² L' e^ℓ` for `c = 2.0795`, `L' ≥ 16.5`, `ℓ ≥ 0`. -/
theorem decay_M3 {L' ℓ : ℝ} (hL : 16.5 ≤ L') (hℓ : 0 ≤ ℓ) :
    (2.0795 + ℓ) ^ 2 * (L' + ℓ) ≤ 1.03 * 2.0795 ^ 2 * L' * rexp ℓ := by
  have he := Real.sum_le_exp_of_nonneg hℓ 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have h3 : 0 ≤ ℓ ^ 3 := by positivity
  have h2 : 0 ≤ ℓ ^ 2 := by positivity
  have hL0 : 0 ≤ L' := by linarith
  nlinarith [mul_nonneg hL0 hℓ, mul_nonneg hL0 h2, mul_nonneg hL0 h3, mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ) ≤ 1.03 * 2.0795 ^ 2 * L')]

/-- `(2/3)(a√a - b√b) ≤ √a (a - b)` for `0 ≤ b ≤ a`. -/
theorem three_halves_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    2 / 3 * (a * √a - b * √b) ≤ √a * (a - b) := by
  have ha : 0 ≤ a := hb.trans hab
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hs : √b ≤ √a := Real.sqrt_le_sqrt hab
  have h0 : 0 ≤ √b := Real.sqrt_nonneg _
  -- `a√a - b√b = (√a - √b)(a + √a√b + b)` and `a + √(ab) + b ≤ 3a/2 + ... `
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (sq_nonneg (√a - √b)), mul_nonneg h0 (sub_nonneg.2 hs),
    mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hs)]

/-! ### Definitions of the bounding functions -/

noncomputable def a1F0 (L : ℝ) : ℝ := 1.7882 * Real.log (L - 1.7917) + 0.9549
noncomputable def a1G (L : ℝ) : ℝ := Real.log (L - 6.0119) - 0.732
noncomputable def a1X0 (L : ℝ) : ℝ := (L - 8.09) + (L - 1.0986) * a1G L
noncomputable def a1B0 (L : ℝ) : ℝ := 0.15107 * (L - 8.09) + 0.0501
noncomputable def a1F2 (L : ℝ) : ℝ := 1.7882 * Real.log (2 * L) + 0.9549

/-- The secondary terms of case (a1), divided by `T^{5/2}`. -/
noncomputable def a1SEC (L : ℝ) : ℝ :=
  4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
    0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
    1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) + 0.028572 * √(2 * L - 7.1106))) +
  8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) +
  4 * √(0.24083 * a1F2 L / 2) * (0.057144 + 0.13418 * √(2 * L))

/-! ### `q/φ(q)` for `q ≥ 10⁶` -/

theorem div_totient_le_large {q : ℕ} (hq : (1e6 : ℝ) ≤ q) :
    (q : ℝ) / Nat.totient q ≤ 1.7882 * Real.log (Real.log q) + 0.9549 := by
  have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
  have h1 := Prelim.div_totient_lt hq1 (by linarith) le_rfl
  have hl : 13.81 ≤ Real.log q := log_1e6_ge.trans (Real.log_le_log (by norm_num) hq)
  have hll : 2.625 ≤ Real.log (Real.log q) := log_1381_ge.trans (Real.log_le_log (by norm_num) hl)
  have hg := exp_gamma_le_sharp
  have h2 : 2.50637 / Real.log (Real.log q) ≤ 0.9549 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : rexp eulerMascheroniConstant * Real.log (Real.log q) ≤
      1.7882 * Real.log (Real.log q) := mul_le_mul_of_nonneg_right hg (by linarith)
  linarith

/-! ### The main term -/


