-- Prove2me | Definitions.hex_e1.hex_a7.Def_Helfgott_MellinG7
-- name    : Helfgott_MellinG7
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:44:43.862071+00:00
-- url     : https://prove2.me/theorems/e1a7c8f3-5db9-5eb6-95b3-ea41b8d98abe
-- title:
--   Mellin core MellinG7
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
import Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
import Definitions.hex_a7.hex_ed.Def_Helfgott_MellinG1
import Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
import Definitions.hex_cd.hex_06.Def_Helfgott_MellinG3
import Definitions.hex_73.hex_e0.Def_Helfgott_MellinG4
import Definitions.hex_66.hex_aa.Def_Helfgott_MellinG5
import Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6

set_option maxHeartbeats 0

/- ===== TernaryGoldbach/Explicit/ExplicitBound.lean ===== -/

/-!
# The explicit-formula bound for `S_χ(δ, x)` (`χ` primitive, `χ ≠ 1`)

`explicit_formula` + `zero_sum_bound` + the line `ℜs = −1/2` (`|L'/L| ≤ (2/log 2 + 4.8)(D_N + 37 + 2.6|y|)`,
`|G_δ| ≤ 112 e^{−θ_δ|y|}`):
`|S_χ(δ, x)| ≤ E₀ + E₁ √x + E₂ x + V/(2π√x)` under GRH up to `T₀ ≥ max(10π|δ|, 50)`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace TernaryGoldbach.Explicit

theorem integral_exp_neg_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, Real.exp (-(θ * |y|)) = 2 / θ := by
  have := integral_comp_abs (f := fun t => Real.exp (-(θ * t)))
  rw [this]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := θ) one_pos hθ
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  rw [h]; ring

theorem integral_abs_mul_exp_neg_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, |y| * Real.exp (-(θ * |y|)) = 2 / θ ^ 2 := by
  have := integral_comp_abs (f := fun t => t * Real.exp (-(θ * t)))
  rw [this]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := θ) two_pos hθ
  have e : ∫ t in Ioi (0:ℝ), t * Real.exp (-(θ * t)) =
      ∫ t in Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-(θ * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num
  rw [e, h, Real.Gamma_two, Real.rpow_two]
  field_simp

theorem integrable_abs_mul_exp {θ : ℝ} (hθ : 0 < θ) :
    Integrable fun y : ℝ => |y| * Real.exp (-(θ * |y|)) := by
  refine ((integrable_exp_neg_abs (c := θ / 2) (by positivity)).const_mul (2 / θ)).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ha : θ / 2 * |y| ≤ Real.exp (θ / 2 * |y|) := by
    linarith [Real.add_one_le_exp (θ / 2 * |y|)]
  have hE : Real.exp (θ / 2 * |y|) * Real.exp (-(θ * |y|)) = Real.exp (-(θ / 2 * |y|)) := by
    rw [← Real.exp_add]; try ring_nf
  calc |y| * Real.exp (-(θ * |y|)) = 2 / θ * (θ / 2 * |y| * Real.exp (-(θ * |y|))) := by
        field_simp
    _ ≤ 2 / θ * (Real.exp (θ / 2 * |y|) * Real.exp (-(θ * |y|))) := by gcongr
    _ = 2 / θ * Real.exp (-(θ / 2 * |y|)) := by rw [hE]

/-- The vertical-line constant `V = 112 (2/log 2 + 4.8)((D_N + 37)(2/θ_δ) + 2.6 (2/θ_δ²))`. -/
noncomputable def Vb (N : ℕ) (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * ((DN N + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

/-- **The line `ℜs = −1/2`**: `|∫ hInt(−1/2 + iy) dy| ≤ x^{−1/2} V`. -/
theorem norm_integral_hInt_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hInt χ δ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * Vb N δ := by
  set θ := thetaD δ with hθ
  have hθ0 : 0 < θ := thetaD_pos δ
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hc₁0 : 0 ≤ c₁ := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have hD : 0 ≤ DN N + 37 := by linarith [DN_nonneg N]
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * 112 * c₁ *
    ((DN N + 37) * Real.exp (-(θ * |y|)) + 2.6 * (|y| * Real.exp (-(θ * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθ0).const_mul (DN N + 37)).add
      ((integrable_abs_mul_exp hθ0).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hInt χ δ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    rw [hInt, norm_mul, norm_mul, norm_cpow_x hx, hsre]
    have hL := norm_logDeriv_L_left hχ hχ1 y
    have hLB := LB_le_linear (N := N) y
    have hL' : ‖logDeriv χ.LFunction s‖ ≤ c₁ * (DN N + 37 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (BT N y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (BT N y / 0.355) =
          c₁ * Real.log (BT N y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hLB hc₁0
    have hGs := norm_G_uniform s δ (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
    rw [hsim] at hGs
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv χ.LFunction s‖ * (‖Gr s δ 0‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (DN N + 37 + 2.6 * |y|)) * (112 * Real.exp (-(θ * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hL' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθ0).const_mul _)
    ((integrable_abs_mul_exp hθ0).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθ0, integral_abs_mul_exp_neg_mul_abs hθ0]
  unfold Vb; rw [← hθ, ← hc₁]; ring

/-- **The explicit-formula bound** (`χ` primitive, `χ ≠ 1`): under GRH up to `T₀ ≥ max(10π|δ|, 50)`,
for `x ≥ 1`, `|S_χ(δ, x)| ≤ E₀ + E₁ √x + E₂ x + x^{−1/2} V/(2π)`. -/
theorem norm_Ssum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2) :
    ‖Ssum χ δ x‖ ≤ E0b N + √x * E1b N T0 + x * E2b N T0 δ + x ^ (-(1 / 2) : ℝ) * Vb N δ / (2 * π) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula hχ hχ1 δ hx0
  set I0 := ∫ y : ℝ, hInt χ δ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have h1 : ‖-Ssum χ δ x - (1 / (2 * π) : ℂ) * I0‖ ≤ E0b N + √x * E1b N T0 + x * E2b N T0 δ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k =>
      zero_sum_bound hχ hχ1 δ hx hT0 hG (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * Vb N δ / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hInt_le hχ hχ1 δ hx0) (by positivity)
  have e : Ssum χ δ x = -((-Ssum χ δ x - (1 / (2 * π) : ℂ) * I0) + (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

/-! ## Monotonicity in `|δ|` (for averaging over `δ ↦ δr`, `0 < r ≤ 1`) -/

theorem gauss_sq_anti {u u' : ℝ} (hu : 10 ≤ u) (huu : u ≤ u') :
    u' ^ 2 * Real.exp (-0.1065 * u' ^ 2) ≤ u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
  have h1 : u' ^ 2 ≤ u ^ 2 * Real.exp ((u' ^ 2 - u ^ 2) / u ^ 2) :=
    le_mul_exp_sub (by positivity) (by nlinarith)
  have h2 : (u' ^ 2 - u ^ 2) / u ^ 2 ≤ 0.1065 * (u' ^ 2 - u ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    have hu2 : 100 ≤ u ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu2 hd]
  calc u' ^ 2 * Real.exp (-0.1065 * u' ^ 2)
      ≤ u ^ 2 * Real.exp (0.1065 * (u' ^ 2 - u ^ 2)) * Real.exp (-0.1065 * u' ^ 2) := by
        gcongr; exact h1.trans (by gcongr)
    _ = u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; try ring_nf

theorem EA_mono {T0 δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hT : 10 * π * |δ| ≤ T0) :
    EA T0 (δ * r) ≤ EA T0 δ := by
  by_cases hδ : δ = 0
  · simp [EA, hδ]
  have hδr : δ * r ≠ 0 := mul_ne_zero hδ hr.ne'
  have hδ0 : 0 < |δ| := abs_pos.2 hδ
  unfold EA
  rw [if_neg hδr, if_neg hδ]
  have hP : 0 < π * |δ| := by positivity
  have hu : 10 ≤ T0 / (π * |δ|) := by rw [le_div_iff₀ hP]; linarith
  have huu : T0 / (π * |δ|) ≤ T0 / (π * |δ * r|) := by
    rw [abs_mul, abs_of_pos hr]
    have hT0 : 0 ≤ T0 := by have := Real.pi_pos; nlinarith
    apply div_le_div_of_nonneg_left hT0 (by positivity)
    nlinarith [Real.pi_pos]
  have := gauss_sq_anti hu huu
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

theorem rhoA_mono {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : rhoA (δ * r) ≤ rhoA δ := by
  unfold rhoA
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, abs_mul, abs_of_pos hr]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have := Real.pi_pos
  have : |δ| * r ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hr1
  nlinarith

theorem inv_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : 1 / (1 - a) ≤ 1 / (1 - b) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem E2b_mono {N : ℕ} [NeZero N] {T0 δ r : ℝ} (hT0 : 0 < T0) (hr : 0 < r) (hr1 : r ≤ 1)
    (hT : 10 * π * |δ| ≤ T0) : E2b N T0 (δ * r) ≤ E2b N T0 δ := by
  unfold E2b
  have hZ := Z3_nonneg N T0
  have hc := c3_nonneg hT0
  have h1 := inv_one_sub_mono (rhoA_mono (δ := δ) hr hr1) (rhoA_lt_one δ)
  have h0 : 0 ≤ 1 / (1 - rhoA (δ * r)) := by have := rhoA_lt_one (δ * r); rw [one_div]; exact inv_nonneg.2 (by linarith)
  have h2 : 1 / (1 - rhoA (δ * r)) ^ 2 ≤ 1 / (1 - rhoA δ) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, div_pow, one_pow] at this
  have hA := EA_mono (T0 := T0) hr hr1 hT
  have hA0 := EA_nonneg T0 (δ * r)
  have hX : 2 * Z3 N T0 / (1 - rhoA (δ * r)) + 2 * c3 T0 / (1 - rhoA (δ * r)) ^ 2 ≤
      2 * Z3 N T0 / (1 - rhoA δ) + 2 * c3 T0 / (1 - rhoA δ) ^ 2 := by
    rw [div_eq_mul_one_div (2 * Z3 N T0), div_eq_mul_one_div (2 * c3 T0),
      div_eq_mul_one_div (2 * Z3 N T0) (1 - rhoA δ), div_eq_mul_one_div (2 * c3 T0) ((1 - rhoA δ) ^ 2)]
    gcongr
  have hX0 : 0 ≤ 2 * Z3 N T0 / (1 - rhoA (δ * r)) + 2 * c3 T0 / (1 - rhoA (δ * r)) ^ 2 := by
    have := rhoA_lt_one (δ * r)
    have : 0 < 1 - rhoA (δ * r) := by linarith
    positivity
  have := mul_le_mul hA hX hX0 (EA_nonneg T0 δ)
  linarith

theorem thetaD_anti {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : thetaD δ ≤ thetaD (δ * r) := by
  unfold thetaD
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [abs_mul, abs_of_pos hr]
  have : |δ| * r ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hr1
  linarith

theorem Vb_nonneg (N : ℕ) [NeZero N] (δ : ℝ) : 0 ≤ Vb N δ := by
  unfold Vb
  have := DN_nonneg N
  have := thetaD_pos δ
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Vb_mono {N : ℕ} [NeZero N] {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Vb N (δ * r) ≤ Vb N δ := by
  unfold Vb
  have hθ := thetaD_anti (δ := δ) hr hr1
  have hθ0 := thetaD_pos δ
  have hD := DN_nonneg N
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  gcongr

theorem E0b_nonneg (N : ℕ) [NeZero N] : 0 ≤ E0b N := by
  unfold E0b
  exact mul_nonneg (by norm_num) (div_nonneg (log_BP_pos N _).le
    (log_ratio_pos (by norm_num) (by norm_num)).le)

theorem E1b_nonneg (N : ℕ) [NeZero N] (T0 : ℝ) : 0 ≤ E1b N T0 := by
  unfold E1b; exact mul_nonneg (ZL_nonneg N T0) (by positivity)

/-- `log(B'_T/0.355)` as a sum. -/
theorem log_BP_eq (N : ℕ) [NeZero N] (T : ℝ) :
    Real.log (BP N T / 0.355) = Real.log 1400 + 9 * Real.log N + Real.log (N + 1) +
      Real.log (|T| + 22) + 10 * Real.log (1.25 * (|T| + 11)) - Real.log 0.355 := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold BP
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by positivity)]
  push_cast; ring

theorem inv_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) : 1 / (1 - Real.exp (-a)) ≤ 1 + 1 / a := by
  have h1 : Real.exp (-a) ≤ 1 / (1 + a) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp a])
  have h2 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
    have : 1 - 1 / (1 + a) = a / (1 + a) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-a)) ≤ 1 / (a / (1 + a)) :=
        one_div_le_one_div_of_le (by positivity) h2
    _ = 1 + 1 / a := by field_simp; ring

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/ZetaBound.lean ===== -/

/-!
# The explicit-formula bound for `ζ` (`q = 1`)

Under RH up to `T₀ ≥ max(10π|δ|, 50)`, for `x ≥ 1`:
`|Σ Λ(n) e(δn/x) η(n/x) − M(1) x| ≤ E₀ + E₁√x + E₂ x + V_ζ/(2π√x)`, `M(1) = ∫₀^∞ η(t) e(δt) dt = η̂(−δ)`,
from `explicit_formula_zeta`, `zero_sum_boundG` (with `B''_ζ`, `κ = 10`) and the line `ℜs = −1/2`.
-/

open Complex MeasureTheory Set Filter Metric FourierTransform
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

/-- The tail bound for `G_δ` in the floor form used by `zero_sum_boundG`. -/
theorem norm_G_tail_floor {δ T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {s : ℂ} (hr1 : -1 ≤ s.re)
    (hr2 : s.re ≤ 1) (hτ : T0 < |s.im|) :
    ‖Gr s δ 0‖ ≤ EB T0 * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
      EA T0 δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ := by
  have hT00 : 0 < T0 := by linarith [le_max_right (10 * π * |δ|) 50]
  set k := ⌊(|s.im| - T0) / 4.4⌋₊ with hk
  have hkle : (k : ℝ) * 4.4 ≤ |s.im| - T0 := by
    have h0 : 0 ≤ (|s.im| - T0) / 4.4 := div_nonneg (by linarith) (by norm_num)
    have := Nat.floor_le h0
    rwa [le_div_iff₀ (by norm_num)] at this
  have hGt := norm_G_tail s δ hr1 hr2 hT0 hτ.le
  have hB' : Real.exp (-0.1398 * (|s.im| - T0)) ≤ rhoB ^ k := by
    unfold rhoB; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith
  have hA' : EA T0 δ * Real.exp (-1.93 * ((|s.im| - T0) / (π * |δ|))) ≤ EA T0 δ * rhoA δ ^ k := by
    by_cases hδ : δ = 0
    · unfold EA; simp [hδ]
    · refine mul_le_mul_of_nonneg_left ?_ (EA_nonneg T0 δ)
      unfold rhoA; rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hδ0 : 0 < |δ| := abs_pos.2 hδ
      have hP : 0 < π * |δ| := by positivity
      have h1 : (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (|s.im| - T0) / (π * |δ|) := by
        calc (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (k : ℝ) * 4.4 / (π * |δ|) := by
              apply div_le_div_of_nonneg_left (by positivity) hP; nlinarith [Real.pi_pos]
          _ ≤ _ := div_le_div_of_nonneg_right hkle hP.le
      have e : (k : ℝ) * -(1.93 * 4.4 / (π * (|δ| + 1))) =
          -1.93 * ((k : ℝ) * 4.4 / (π * (|δ| + 1))) := by ring
      rw [e]; nlinarith
  have := mul_le_mul_of_nonneg_left hB' (EB_nonneg hT00.le)
  linarith

/-- The vertical-line constant for `ζ`. -/
noncomputable def Vz (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * (40 * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

/-- **The line `ℜs = −1/2` for `ζ`**: `|∫ hZeta(−1/2 + iy) dy| ≤ x^{−1/2} V_ζ`. -/
theorem norm_integral_hZeta_le (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hZeta (fδ δ) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * Vz δ := by
  set θ := thetaD δ with hθ
  have hθ0 : 0 < θ := thetaD_pos δ
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₁1 : 2 / 3 ≤ c₁ := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    rw [hc₁]; linarith
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * 112 * c₁ *
    (40 * Real.exp (-(θ * |y|)) + 2.6 * (|y| * Real.exp (-(θ * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθ0).const_mul 40).add
      ((integrable_abs_mul_exp hθ0).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta (fδ δ) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
    have hz : riemannZeta s ≠ 0 :=
      zeta_ne_zero_of_zetaF hs1 (zetaF_ne_zero_strip (by rw [hsre]; norm_num) (by rw [hsre]; norm_num))
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x hx, hsre, mellin_fδ]
    have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
      rw [logDeriv_zetaF_eq hs1 hz]; ring
    have hL := norm_logDeriv_leftD ldatum_zeta y
    have hLB := log_Bz_le y
    have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
          c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
    have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre] at this
      norm_num at this ⊢; linarith
    have hld' : ‖logDeriv riemannZeta s‖ ≤ c₁ * (40 + 2.6 * |y|) := by
      rw [hld]; refine (norm_sub_le _ _).trans ?_; nlinarith
    have hGs := norm_G_uniform s δ (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
    rw [hsim] at hGs
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (‖Gr s δ 0‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (40 + 2.6 * |y|)) * (112 * Real.exp (-(θ * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hld' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθ0).const_mul _)
    ((integrable_abs_mul_exp hθ0).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθ0, integral_abs_mul_exp_neg_mul_abs hθ0]
  unfold Vz; rw [← hθ, ← hc₁]; ring

/-- `M(1) = ∫₀^∞ t² e^{−t²/2} e(δt) dt = η̂(−δ)` (`η` cut off at `0`). -/
theorem mellin_fδ_one (δ : ℝ) :
    mellin (fδ δ) 1 = 𝓕 (fun u : ℝ => ((if 0 < u then u ^ 2 * Real.exp (-u ^ 2 / 2) else 0 : ℝ) : ℂ)) (-δ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * -δ) * Complex.I) •
    (((if 0 < v then v ^ 2 * Real.exp (-v ^ 2 / 2) else 0 : ℝ) : ℂ)) with hg
  have hR : ∫ v : ℝ, g v = ∫ v in Ioi (0:ℝ), g v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      have : ¬ 0 < u := hu
      simp [hg, this])).symm
  rw [hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [hg, sub_self, Complex.cpow_zero, if_pos ht, fδ, smul_eq_mul]
  push_cast; try ring_nf

/-- The error term for `q = 1`. -/
noncomputable def errZ (T0 δ x : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) + E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    112 * Z3g BPz2 0 / x + Vz δ / (2 * π * (x * √x))

/-- **The explicit-formula bound for `ζ`**: under RH up to `T₀ ≥ max(10π|δ|, 50)`, for `x ≥ 1`,
`|Σ Λ(n) η(n/x) e(δn/x) − M(1) x| ≤ errZ(T₀, δ, x) x`. -/
theorem norm_SsumG_zeta_le (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2) :
    ‖SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - mellin (fδ δ) 1 * x‖ ≤ errZ T0 δ x * x := by
  have hx0 : 0 < x := by linarith
  have h50 : 50 ≤ T0 := (le_max_right _ _).trans hT0
  have hT00 : 0 < T0 := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_zeta (goodSmoothing_fδ δ) hx0
  set I0 := ∫ y : ℝ, hZeta (fδ δ) x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  -- the zero sum
  have hG : ∀ ρ : ℂ, zetaF ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
    have : riemannZeta ρ = 0 := by
      rw [zetaF_of_ne hρ1] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hρ1
      · exact h
    exact hRH ρ this h1 h2 h3
  have hbound : ∀ T : ℝ, ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) *
      (mellin (fδ δ) u * (x : ℂ) ^ u)‖ ≤
      112 * Z3g BPz2 0 + √x * E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) +
        x * E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) := by
    intro T
    refine zero_sum_boundG polyDatum_zeta2 (fun T u hu => zerosRectD_zetaF_cases hu) h50 hG
      (mellin (fδ δ)) (G0 := 112) (by rw [mellin_fδ]; simpa using norm_G_uniform 0 δ (by simp) (by simp))
      (F := fline δ) (F' := flineD δ) (fun t => by rw [mellin_fδ, fline])
      (hasDerivAt_fline δ) (continuous_flineD δ) (by positivity) (by positivity)
      (integrable_norm_sq_fline δ) (integrable_norm_sq_flineD δ) (integral_norm_sq_fline_le δ)
      (integral_norm_sq_flineD_le δ) (EB_nonneg hT00.le) (EA_nonneg T0 δ) (Real.exp_pos _).le
      rhoB_lt_one (Real.exp_pos _).le (rhoA_lt_one δ) (fun s h1 h2 h3 => by
        rw [mellin_fδ]; exact norm_G_tail_floor hT0 (by linarith) h2.le h3) hx T
  have h1 : ‖mellin (fδ δ) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - (1 / (2 * π) : ℂ) * I0‖ ≤
      112 * Z3g BPz2 0 + √x * E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) +
        x * E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hbound (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * Vz δ / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hZeta_le δ hx0) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - mellin (fδ δ) 1 * x =
      -((mellin (fδ δ) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - (1 / (2 * π) : ℂ) * I0) +
        (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold errZ
  have hs0 : 0 < √x := Real.sqrt_pos.2 hx0
  have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hrp : x ^ (-(1 / 2) : ℝ) = 1 / √x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  set s := √x with hs_def
  rw [← hs]
  field_simp
  ring

/-! ## Monotonicity in `|δ|` -/

theorem E2g_mono_A {B : ℝ → ℝ} {κ T0 EB' EA1 EA2 ρB ρ1 ρ2 : ℝ} (hZ : 0 ≤ Z3g B T0)
    (hc : 0 ≤ c3g κ T0) (hEA1 : 0 ≤ EA1) (hEA : EA1 ≤ EA2) (_hρ10 : 0 ≤ ρ1) (hρ : ρ1 ≤ ρ2)
    (hρ2 : ρ2 < 1) : E2g B κ T0 EB' EA1 ρB ρ1 ≤ E2g B κ T0 EB' EA2 ρB ρ2 := by
  unfold E2g
  have h1 := inv_one_sub_mono hρ hρ2
  have h0 : 0 ≤ 1 / (1 - ρ1) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have h2 : 1 / (1 - ρ1) ^ 2 ≤ 1 / (1 - ρ2) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, div_pow, one_pow] at this
  have hX : 2 * Z3g B T0 / (1 - ρ1) + 2 * c3g κ T0 / (1 - ρ1) ^ 2 ≤
      2 * Z3g B T0 / (1 - ρ2) + 2 * c3g κ T0 / (1 - ρ2) ^ 2 := by
    rw [div_eq_mul_one_div (2 * Z3g B T0), div_eq_mul_one_div (2 * c3g κ T0),
      div_eq_mul_one_div (2 * Z3g B T0) (1 - ρ2), div_eq_mul_one_div (2 * c3g κ T0) ((1 - ρ2) ^ 2)]
    gcongr
  have hX0 : 0 ≤ 2 * Z3g B T0 / (1 - ρ1) + 2 * c3g κ T0 / (1 - ρ1) ^ 2 := by
    have : 0 < 1 - ρ1 := by linarith
    positivity
  have := mul_le_mul hEA hX hX0 (hEA1.trans hEA)
  linarith

theorem E2z_mono {T0 δ r : ℝ} (hT0 : 0 < T0) (hr : 0 < r) (hr1 : r ≤ 1) (hT : 10 * π * |δ| ≤ T0) :
    E2g BPz2 10 T0 (EB T0) (EA T0 (δ * r)) rhoB (rhoA (δ * r)) ≤
      E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) :=
  E2g_mono_A (div_nonneg (polyDatum_zeta2.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le)
    (div_nonneg (div_nonneg (by norm_num) hT0.le) (log_ratio_pos (by norm_num) (by norm_num)).le)
    (EA_nonneg T0 _) (EA_mono hr hr1 hT) (Real.exp_pos _).le (rhoA_mono hr hr1) (rhoA_lt_one δ)

theorem Vz_nonneg (δ : ℝ) : 0 ≤ Vz δ := by
  unfold Vz
  have := thetaD_pos δ
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Vz_mono {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Vz (δ * r) ≤ Vz δ := by
  unfold Vz
  have hθ := thetaD_anti (δ := δ) hr hr1
  have hθ0 := thetaD_pos δ
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  gcongr

theorem E1z_nonneg (T0 : ℝ) : 0 ≤ E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) := by
  unfold E1g ZLg
  exact mul_nonneg (div_nonneg (polyDatum_zeta2.log_pos _).le
    (log_ratio_pos (by norm_num) (by norm_num)).le) (by positivity)

theorem Z3z_nonneg : 0 ≤ Z3g BPz2 0 :=
  div_nonneg (polyDatum_zeta2.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/EtaPlusMellin.lean ===== -/

/-!
# The Mellin transform of `η₊(t) e(δt)`

`h_H(t) = ∫_{|ξ| ≤ H/2π} t^{2πiξ} ĝ(ξ) dξ` (`MajorArcs.hH_eq_fourier`, `g(u) = h(eᵘ)`), so for `ℜs > −1`
`M₊(s) = ∫_{|ξ| ≤ H/2π} ĝ(ξ) G_δ(s − 1 + 2πiξ) dξ` (`H = 200`), and the bounds for `G_δ` (shifted by at most
`H` in height) transfer to `M₊`.
-/

open Complex MeasureTheory Set Filter Asymptotics FourierTransform
open scoped Real Topology

namespace TernaryGoldbach.Explicit

open TernaryGoldbach.MajorArcs (gC gL hH_eq_fourier integrable_gC)
open TernaryGoldbach.Helfgott (hH etaPlus)

/-- `a = H/2π`, `H = 200`. -/
noncomputable def aH : ℝ := 200 / (2 * π)

theorem aH_pos : 0 < aH := by unfold aH; positivity

/-- The Fourier representation of `h_H`. -/
noncomputable def hHc (t : ℝ) : ℂ :=
  ∫ ξ in Icc (-aH) aH, Complex.exp (↑(2 * π * ξ * Real.log t) * I) * 𝓕 gC ξ

theorem hH_eq_hHc {t : ℝ} (ht : 0 < t) : (hH 200 t : ℂ) = hHc t := by
  rw [hH_eq_fourier (by norm_num) ht, hHc, aH]

/-- `C_g = ∫ |g|`. -/
noncomputable def Cg : ℝ := ∫ u, ‖gC u‖

theorem norm_fourier_gC_le (ξ : ℝ) : ‖𝓕 gC ξ‖ ≤ Cg := by
  rw [Cg]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) gC ξ

theorem Cg_nonneg : 0 ≤ Cg := integral_nonneg fun _ => norm_nonneg _

theorem continuous_fourier_gC' : Continuous (𝓕 gC) := MajorArcs.continuous_fourier_gC

theorem continuousAt_hHc {t₀ : ℝ} (ht₀ : 0 < t₀) : ContinuousAt hHc t₀ := by
  unfold hHc
  refine continuousAt_of_dominated (bound := fun ξ => Cg) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t => ?_
    exact ((by fun_prop : Continuous fun ξ : ℝ => Complex.exp (↑(2 * π * ξ * Real.log t) * I)).mul
      continuous_fourier_gC').aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_fourier_gC_le ξ
  · refine Eventually.of_forall fun ξ => ?_
    have hlog : ContinuousAt Real.log t₀ := Real.continuousAt_log ht₀.ne'
    exact ((Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul hlog))).mul continuousAt_const)).mul continuousAt_const)

theorem abs_hH_le {t : ℝ} (ht : 0 ≤ t) : |hH 200 t| ≤ 3.15 := TernaryGoldbach.Helfgott.abs_hH200_le ht

/-- `φ₊(t) = η₊(t) e(δt)`. -/
noncomputable def fP (δ t : ℝ) : ℂ := ((etaPlus t : ℝ) : ℂ) * Complex.exp (2 * π * I * δ * t)

theorem norm_fP (δ t : ℝ) : ‖fP δ t‖ = |etaPlus t| := by
  rw [fP, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : ‖Complex.exp (2 * π * I * δ * t)‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, mul_one]

theorem norm_fP_le {δ t : ℝ} (ht : 0 ≤ t) : ‖fP δ t‖ ≤ 3.15 * (t * Real.exp (-t ^ 2 / 2)) := by
  rw [norm_fP, TernaryGoldbach.Helfgott.etaPlus, abs_mul, abs_mul, abs_of_nonneg ht,
    abs_of_pos (Real.exp_pos _)]
  have := abs_hH_le ht
  have h0 : 0 ≤ t * Real.exp (-t ^ 2 / 2) := by positivity
  nlinarith

theorem fP_eq {δ t : ℝ} (ht : 0 < t) :
    fP δ t = hHc t * (((t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (2 * π * I * δ * t)) := by
  rw [fP, ← hH_eq_hHc ht, TernaryGoldbach.Helfgott.etaPlus]; push_cast; ring

theorem continuousAt_fP (δ : ℝ) {y : ℝ} (hy : 0 < y) : ContinuousAt (fP δ) y := by
  have hev : fP δ =ᶠ[𝓝 y] fun t => hHc t * (((t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) *
      Complex.exp (2 * π * I * δ * t)) := by
    filter_upwards [lt_mem_nhds hy] with t ht using fP_eq ht
  refine ContinuousAt.congr ?_ hev.symm
  exact (continuousAt_hHc hy).mul (by fun_prop)

theorem continuousOn_fP (δ : ℝ) : ContinuousOn (fP δ) (Ioi 0) := fun _y hy =>
  (continuousAt_fP δ hy).continuousWithinAt

theorem fP_isBigO_top (δ : ℝ) : fP δ =O[atTop] fun t => Real.exp (-1 * t) := by
  refine Asymptotics.IsBigO.of_bound (3.15 * Real.exp 4) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine (norm_fP_le ht).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : Real.exp t * Real.exp (-t ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-1 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - 2)])
  have h3 : Real.exp 2 ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
  calc 3.15 * (t * Real.exp (-t ^ 2 / 2)) ≤ 3.15 * (Real.exp t * Real.exp (-t ^ 2 / 2)) := by gcongr
    _ ≤ 3.15 * (Real.exp 2 * Real.exp (-1 * t)) := by gcongr
    _ ≤ 3.15 * (Real.exp 4 * Real.exp (-1 * t)) := by gcongr
    _ = _ := by ring

theorem fP_isBigO_bot (δ : ℝ) : fP δ =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3.15 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine (norm_fP_le ht.le).trans ?_
  rw [neg_neg, Real.rpow_one, Real.norm_eq_abs, abs_of_pos ht]
  have : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  nlinarith

theorem differentiableAt_mellin_fP (δ : ℝ) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (mellin (fP δ)) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := -1) one_pos
    ((continuousOn_fP δ).locallyIntegrableOn measurableSet_Ioi) (fP_isBigO_top δ) (fP_isBigO_bot δ) hs

theorem mellinConvergent_fP (δ : ℝ) {s : ℂ} (hs : -1 < s.re) : MellinConvergent (fP δ) s :=
  mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := -1) one_pos
    ((continuousOn_fP δ).locallyIntegrableOn measurableSet_Ioi) (fP_isBigO_top δ) (fP_isBigO_bot δ) hs

/-! ## The convolution formula -/

theorem cpow_mul_exp_log {t : ℝ} (ht : 0 < t) (s : ℂ) (ξ : ℝ) :
    (t : ℂ) ^ (s - 1) * Complex.exp (↑(2 * π * ξ * Real.log t) * I) * (t : ℂ) =
      (t : ℂ) ^ (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I - 1) * (t : ℂ) ^ (2 : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : Complex.exp (↑(2 * π * ξ * Real.log t) * I) = (t : ℂ) ^ (((2 * π * ξ : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero ht0, ← Complex.ofReal_log ht.le]
    congr 1; push_cast; ring
  rw [he, ← Complex.cpow_add _ _ ht0, ← Complex.cpow_add _ _ ht0]
  nth_rewrite 2 [show (t : ℂ) = (t : ℂ) ^ (1 : ℂ) from (Complex.cpow_one _).symm]
  rw [← Complex.cpow_add _ _ ht0]
  congr 1; ring

/-- **`M₊(s) = ∫_{|ξ| ≤ a} ĝ(ξ) G_δ(s − 1 + 2πiξ) dξ`** for `ℜs > −1`. -/
theorem mellin_fP_eq (δ : ℝ) {s : ℂ} (hs : -1 < s.re) :
    mellin (fP δ) s = ∫ ξ in Icc (-aH) aH, 𝓕 gC ξ * Gr (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I) δ 0 := by
  set g1 : ℝ → ℂ := fun t => ((t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (2 * π * I * δ * t)
    with hg1
  set F : ℝ → ℝ → ℂ := fun t ξ => (t : ℂ) ^ (s - 1) *
    (Complex.exp (↑(2 * π * ξ * Real.log t) * I) * 𝓕 gC ξ) * g1 t with hF
  have hstep1 : mellin (fP δ) s = ∫ t in Ioi (0:ℝ), ∫ ξ in Icc (-aH) aH, F t ξ := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [smul_eq_mul, fP_eq ht, hHc, ← integral_mul_const, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
    simp only [hF, hg1]; ring
  -- integrability on the product
  have hσ : -1 < s.re := hs
  have hI1 : Integrable (fun t : ℝ => Cg * (t ^ s.re * Real.exp (-t ^ 2 / 2))) (volume.restrict (Ioi 0)) := by
    have := integrableOn_rpow_mul_exp_quad (p := s.re) (a := 1 / 2) (b := 0) hσ (by norm_num)
    refine Integrable.congr (this.const_mul Cg) (Eventually.of_forall fun t => ?_)
    simp only; try ring_nf
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Icc (-aH) aH))) := by
    have hb : Integrable (fun p : ℝ × ℝ => Cg * (p.1 ^ s.re * Real.exp (-p.1 ^ 2 / 2)) * (1 : ℝ))
        ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Icc (-aH) aH))) :=
      Integrable.mul_prod hI1 (integrable_const (1 : ℝ))
    refine hb.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [hF, hg1]
      have h1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) :=
        (Complex.measurable_ofReal.comp measurable_fst).pow_const _
      have h2 : Measurable fun p : ℝ × ℝ => Complex.exp (↑(2 * π * p.2 * Real.log p.1) * I) := by
        refine Complex.measurable_exp.comp (Measurable.mul ?_ measurable_const)
        exact Complex.measurable_ofReal.comp ((measurable_const.mul measurable_snd).mul
          (Real.measurable_log.comp measurable_fst))
      have h3 : Measurable fun p : ℝ × ℝ => 𝓕 gC p.2 := continuous_fourier_gC'.measurable.comp measurable_snd
      have h4 : Measurable fun p : ℝ × ℝ => ((p.1 * Real.exp (-p.1 ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * δ * p.1) := by
        refine Measurable.mul ?_ ?_
        · exact Complex.measurable_ofReal.comp (by fun_prop)
        · exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
      exact (h1.mul (h2.mul h3)).mul h4
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Icc)).2
        (Eventually.of_forall fun p hp => ?_)
      have ht : 0 < p.1 := hp.1
      simp only [Function.uncurry, hF, hg1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_one]
      have hE : ‖Complex.exp (2 * π * I * δ * p.1)‖ = 1 := by rw [Complex.norm_exp]; simp
      have hsr : (s - 1).re = s.re - 1 := by simp
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, abs_of_pos ht, abs_of_pos (Real.exp_pos _), hE,
        mul_one, hsr]
      have hF0 := norm_fourier_gC_le p.2
      have hpow : p.1 ^ (s.re - 1) * p.1 = p.1 ^ s.re := by
        rw [Real.rpow_sub ht, Real.rpow_one, div_mul_cancel₀ _ ht.ne']
      calc p.1 ^ (s.re - 1) * ‖𝓕 gC p.2‖ * (p.1 * Real.exp (-p.1 ^ 2 / 2))
          = ‖𝓕 gC p.2‖ * ((p.1 ^ (s.re - 1) * p.1) * Real.exp (-p.1 ^ 2 / 2)) := by ring
        _ ≤ Cg * (p.1 ^ s.re * Real.exp (-p.1 ^ 2 / 2)) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right hF0 (by positivity)
  rw [hstep1, integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
  rw [Gr_zero_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [hF, hg1]
  have key := cpow_mul_exp_log ht s ξ
  have ht2 : (t : ℂ) ^ (2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
  calc (t : ℂ) ^ (s - 1) * (Complex.exp (↑(2 * π * ξ * Real.log t) * I) * 𝓕 gC ξ) *
        (((t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (2 * π * I * δ * t))
      = 𝓕 gC ξ * (((t : ℂ) ^ (s - 1) * Complex.exp (↑(2 * π * ξ * Real.log t) * I) * (t : ℂ)) *
          (Real.exp (-t ^ 2 / 2) : ℂ) * Complex.exp (2 * π * I * δ * t)) := by push_cast; ring
    _ = 𝓕 gC ξ * ((t : ℂ) ^ (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I - 1) *
          (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (2 * π * I * δ * t))) := by
        rw [key, ht2]; push_cast; ring

/-! ## Bounds for `M₊` -/

/-- `θ'_δ = min(θ_δ, 1/200)`. -/
noncomputable def thP (δ : ℝ) : ℝ := min (thetaD δ) (1 / 200)

theorem thP_pos (δ : ℝ) : 0 < thP δ := lt_min (thetaD_pos δ) (by norm_num)
theorem thP_le (δ : ℝ) : thP δ ≤ thetaD δ := min_le_left _ _
theorem thP_le' (δ : ℝ) : thP δ ≤ 1 / 200 := min_le_right _ _

theorem two_pi_aH : 2 * π * aH = 200 := by unfold aH; field_simp

theorem abs_shift_le {ξ : ℝ} (hξ : ξ ∈ Icc (-aH) aH) : |2 * π * ξ| ≤ 200 := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), ← two_pi_aH]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hξ.1, hξ.2⟩) (by positivity)

theorem norm_mellin_fP_le (δ : ℝ) {s : ℂ} (hs : -1 < s.re) {B : ℝ}
    (hB : ∀ ξ ∈ Icc (-aH) aH, ‖Gr (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I) δ 0‖ ≤ B) :
    ‖mellin (fP δ) s‖ ≤ Cg * B * (2 * aH) := by
  rw [mellin_fP_eq δ hs]
  have hvol : (volume (Icc (-aH) aH)).toReal = 2 * aH := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [aH_pos])]; ring
  rw [← hvol]
  refine norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    fun ξ hξ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_fourier_gC_le ξ) (hB ξ hξ) (norm_nonneg _) Cg_nonneg

theorem im_shift (s : ℂ) (ξ : ℝ) : (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I).im = s.im + 2 * π * ξ := by simp
theorem re_shift (s : ℂ) (ξ : ℝ) : (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I).re = s.re - 1 := by simp

/-- **Uniform bound**: `|M₊(s)| ≤ 2a C_g · 300e · e^{−θ'|ℑs|}` on `−1/2 ≤ ℜs ≤ 2`. -/
theorem norm_mellin_fP_uniform (δ : ℝ) {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖mellin (fP δ) s‖ ≤ Cg * (300 * Real.exp 1) * (2 * aH) * Real.exp (-(thP δ * |s.im|)) := by
  have h := norm_mellin_fP_le δ (s := s) (by linarith)
    (B := 300 * Real.exp 1 * Real.exp (-(thP δ * |s.im|))) fun ξ hξ => by
    have hG := norm_G_uniform_ext (s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I) δ
      (by rw [re_shift]; linarith) (by rw [re_shift]; linarith)
    rw [im_shift] at hG
    refine hG.trans ?_
    have hsh := abs_shift_le hξ
    have hθ := thP_le δ
    have hθ' := thP_le' δ
    have hθ0 := thP_pos δ
    have ha : |s.im| - 200 ≤ |s.im + 2 * π * ξ| := by
      have := abs_sub_abs_le_abs_sub s.im (-(2 * π * ξ)); rw [abs_neg] at this
      have e : s.im - -(2 * π * ξ) = s.im + 2 * π * ξ := by ring
      rw [e] at this; linarith
    have hexp : Real.exp (-(thetaD δ * |s.im + 2 * π * ξ|)) ≤
        Real.exp 1 * Real.exp (-(thP δ * |s.im|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : thP δ * (|s.im| - 200) ≤ thP δ * |s.im + 2 * π * ξ| :=
        mul_le_mul_of_nonneg_left ha hθ0.le
      have h2 : thP δ * |s.im + 2 * π * ξ| ≤ thetaD δ * |s.im + 2 * π * ξ| :=
        mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
      nlinarith
    calc 300 * Real.exp (-(thetaD δ * |s.im + 2 * π * ξ|))
        ≤ 300 * (Real.exp 1 * Real.exp (-(thP δ * |s.im|))) := by gcongr
      _ = _ := by ring
  refine h.trans (le_of_eq ?_)
  ring

theorem goodSmoothing_fP (δ : ℝ) :
    GoodSmoothing (fP δ) (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) where
  continuousAt := fun y hy => continuousAt_fP δ hy
  conv := mellinConvergent_fP δ (by norm_num)
  diff := fun s hs => differentiableAt_mellin_fP δ hs
  c_pos := thP_pos δ
  strip := fun s h1 h2 => norm_mellin_fP_uniform δ h1 (by linarith)

theorem norm_mellin_fP_zero (δ : ℝ) : ‖mellin (fP δ) 0‖ ≤ Cg * 300 * (2 * aH) :=
  norm_mellin_fP_le δ (s := 0) (by norm_num) (B := 300) fun ξ hξ => by
    have hG := norm_G_uniform_ext ((0:ℂ) - 1 + ((2 * π * ξ : ℝ) : ℂ) * I) δ
      (by rw [re_shift]; norm_num) (by rw [re_shift]; norm_num)
    refine hG.trans ?_
    have : Real.exp (-(thetaD δ * |((0:ℂ) - 1 + ((2 * π * ξ : ℝ) : ℂ) * I).im|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := thetaD_pos δ; nlinarith [abs_nonneg ((0:ℂ) - 1 + ((2 * π * ξ : ℝ) : ℂ) * I).im])
    linarith

/-- **The tail above `T₀`** (`T₀ ≥ 200 + max(10π|δ|, 50)`). -/
theorem norm_mellin_fP_tail {δ T0 : ℝ} (hT0 : 200 + max (10 * π * |δ|) 50 ≤ T0) {s : ℂ}
    (hr1 : 0 < s.re) (hr2 : s.re < 1) (hτ : T0 < |s.im|) :
    ‖mellin (fP δ) s‖ ≤ Cg * (2 * aH) * EB (T0 - 200) * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
      Cg * (2 * aH) * EA (T0 - 200) δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ := by
  set k := ⌊(|s.im| - T0) / 4.4⌋₊ with hk
  have hT0' : max (10 * π * |δ|) 50 ≤ T0 - 200 := by linarith
  have h := norm_mellin_fP_le δ (s := s) (by linarith)
    (B := EB (T0 - 200) * rhoB ^ k + EA (T0 - 200) δ * rhoA δ ^ k) fun ξ hξ => by
    have hsh := abs_shift_le hξ
    have ha : |s.im| - 200 ≤ |s.im + 2 * π * ξ| := by
      have := abs_sub_abs_le_abs_sub s.im (-(2 * π * ξ)); rw [abs_neg] at this
      have e : s.im - -(2 * π * ξ) = s.im + 2 * π * ξ := by ring
      rw [e] at this; linarith
    have hτ' : T0 - 200 < |(s - 1 + ((2 * π * ξ : ℝ) : ℂ) * I).im| := by rw [im_shift]; linarith
    have hG := norm_G_tail_floor hT0' (by rw [re_shift]; linarith) (by rw [re_shift]; linarith) hτ'
    rw [im_shift] at hG
    refine hG.trans ?_
    have hkk : k ≤ ⌊(|s.im + 2 * π * ξ| - (T0 - 200)) / 4.4⌋₊ := by
      rw [hk]; apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith
    have hB1 : rhoB ^ ⌊(|s.im + 2 * π * ξ| - (T0 - 200)) / 4.4⌋₊ ≤ rhoB ^ k :=
      pow_le_pow_of_le_one (Real.exp_pos _).le rhoB_lt_one.le hkk
    have hA1 : rhoA δ ^ ⌊(|s.im + 2 * π * ξ| - (T0 - 200)) / 4.4⌋₊ ≤ rhoA δ ^ k :=
      pow_le_pow_of_le_one (Real.exp_pos _).le (rhoA_lt_one δ).le hkk
    have hEB := EB_nonneg (by linarith [le_max_right (10 * π * |δ|) 50] : (0:ℝ) ≤ T0 - 200)
    have hEA := EA_nonneg (T0 - 200) δ
    gcongr
  refine h.trans (le_of_eq ?_)
  ring

end TernaryGoldbach.Explicit


