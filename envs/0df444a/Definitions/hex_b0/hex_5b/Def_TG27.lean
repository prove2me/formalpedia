-- Prove2me | Definitions.hex_b0.hex_5b.Def_TG27
-- name    : TG27
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T02:36:06.348996+00:00
-- url     : https://prove2.me/theorems/b05b0b8f-9c00-5edd-8623-ce1c4a4856b1
-- title:
--   Type I port chunk TG27
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG27
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_12.hex_4b.Def_TG26
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/TypeIITotalGen.lean ====

variable [Fact TernaryGoldbach.PlattGRH]
  [Fact TernaryGoldbach.RamareMoebius]

/-!
# Type II total, general form [H, §6.2.3]

`typeII_gen`: if `S₂ ≤ (m x/(φ L) + (q/φ) W/L) Σ(log p)²` with `L = log(W/c)` on `[V, x/U]`, then
`|S_{II}| ≤ 4x√(m/2φ) √(A B) + …` with `A = log(x/UV) + log c (log log(x/Uc) - log log(V/c))`,
`B = 0.15107 log(x/UV) + 2κ₀ζ³√(x/V)/U`. Instances: (6.37) (`c = 2q`, `m = 1/4`, from (5.54)) and
(6.40) (`c = |δ|q(1+ε₁)/4`, `m = 2/|δ|`, from (5.56)).
-/

open Real Finset MeasureTheory

namespace TernaryGoldbach.MinorArcs

/-- The integrand `G(W)` of our version of [H, (6.20)–(6.37)] (`W·G(W)` bounds
`√S₁ (√S₂ + √S₃)` for `q ≤ V/2e`). -/
noncomputable def Ggen (x U V : ℝ) (q : ℕ) (c m β W : ℝ) : ℝ :=
  x * √(m / (2 * Nat.totient q)) * β / 2 * (1 / W) +
    x * √(m / (2 * Nat.totient q)) * β / 2 * Real.log c * (1 / (W * Real.log (W / c))) +
    x * √(m / (2 * Nat.totient q)) / (2 * β) * (H2 (x / (W * U)) / W) +
    x * √(m / (2 * Nat.totient q)) / (2 * β) * (zeta3 * √x / U) * (1 / (W * √W)) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * (√W / W) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * √(Real.log c) *
      (√W / (W * √(Real.log (W / c)))) +
    1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (1 / (W * √W))

set_option maxHeartbeats 2000000 in
/-- The pointwise bound behind [H, (6.20)–(6.37)] in the range `W ≥ V ≥ 2eq`. -/
theorem pointwise_gen' {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) {A : ℝ} (hVA : (V : ℝ) ≤ A) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m)
    (hcV : c * rexp 1 ≤ A)
    (hS2gen : ∀ W ∈ Set.Icc A (x / U), S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (m * x / (Nat.totient q * Real.log (W / c)) + q / Nat.totient q * (W / Real.log (W / c))) *
        logSqSum (max V (W / 2)) W)
    {β : ℝ} (hβ : 0 < β) {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * Ggen x U V q c m β W := by
  obtain ⟨hAW, hWx⟩ := hW
  have hVW : (V : ℝ) ≤ W := hVA.trans hAW
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hc0 : 0 < c := by linarith
  have h2qW : c * rexp 1 ≤ W := by linarith
  have hL1 : 1 ≤ Real.log (W / c) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]; linarith
  set L := Real.log (W / c)
  have hlogW : Real.log W = L + Real.log c := by
    simp only [L]; rw [Real.log_div hW0.ne' (by positivity)]; ring
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2q : 0 ≤ Real.log c := Real.log_nonneg hc1
  -- `S₁ ≤ (x/W) h`, `0 ≤ h ≤ κ₁`.
  set h := H2 (x / (W * U)) + zeta3 * √(x / W) / U
  have hS1 : S1 x U W ≤ x / W * h := by
    refine (S1_bound hx hW0 hU1).trans (le_of_eq ?_)
    simp only [h, zeta3]
    rw [rpow_three_halves _ hx.le, rpow_three_halves _ hW0.le, Real.sqrt_div' _ hW0.le]
    have : 0 < √W := Real.sqrt_pos.2 hW0
    field_simp
  have hh0 : 0 ≤ h := by
    have := H2_nonneg (x / (W * U)); have := zeta3_nonneg; positivity
  have hhk : h ≤ kap1 x U V := by
    simp only [h, kap1]
    have h1 := H2_le (x / (W * U))
    have h2 : √(x / W) ≤ √(x / V) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hx.le (by linarith) hVW)
    have := zeta3_nonneg
    have : zeta3 * √(x / W) / U ≤ zeta3 * √(x / V) / U := by gcongr
    linarith
  -- `S₂ ≤ P + R`.
  have hW'1 : W / 2 ≤ max (V : ℝ) (W / 2) := le_max_right _ _
  have hW'2 : max (V : ℝ) (W / 2) ≤ W := max_le hVW (by linarith)
  have hS2 := hS2gen W ⟨hAW, hWx⟩
  have hlog := logSqSum_le_half (by linarith) hW'1 (W := W)
  set P := m * x / (Nat.totient q * L) * (1 / 2 * W * Real.log W)
  set R := q / Nat.totient q * (W / L) * (1 / 2 * W * Real.log W)
  have hlW : 0 ≤ Real.log W := by linarith
  have hP0 : 0 ≤ P := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hS2' : S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤ P + R := by
    refine hS2.trans ?_
    simp only [P, R]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  set κ := kap1 x U V
  have hκ0 : 0 ≤ κ := hh0.trans hhk
  set a := √(x / W * h)
  set S3 := (x / (2 * W) + 1) * (1.4262 ^ 2 * W)
  have hsqrt_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun u v hu hv => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have hL0 : 0 < L := by linarith
  have hsW : 0 < √W := Real.sqrt_pos.2 hW0
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  -- T1: the main term, by AM-GM.
  have T1 : a * √P ≤ x * √(m / (2 * Nat.totient q)) *
      ((β * (1 + Real.log c / L) + h / β) / 2) := by
    have e1 : x / W * h * P = (x * √(m / (2 * Nat.totient q))) ^ 2 *
        ((β * (1 + Real.log c / L)) * (h / β)) := by
      simp only [P]
      rw [mul_pow, Real.sq_sqrt (by positivity), hlogW]
      field_simp
    rw [← Real.sqrt_mul (by positivity), e1, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    gcongr
    exact sqrt_le_amgm (by positivity) (by positivity)
  -- T2.
  have T2 : a * √R ≤ √(κ * q * x / (2 * Nat.totient q)) * √W *
      (1 + √(Real.log c) / √L) := by
    have ha : a ≤ √(κ * x / W) := Real.sqrt_le_sqrt (by
      rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
    have e2 : κ * x / W * R = κ * q * x / (2 * Nat.totient q) * (W * (1 + Real.log c / L)) := by
      simp only [R]; rw [hlogW]; field_simp
    calc a * √R ≤ √(κ * x / W) * √R := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = √(κ * q * x / (2 * Nat.totient q)) * √W * √(1 + Real.log c / L) := by
          rw [← Real.sqrt_mul (by positivity), e2, Real.sqrt_mul (by positivity),
            Real.sqrt_mul hW0.le]; ring
      _ ≤ _ := by
          gcongr
          refine (sqrt_one_add_le (by positivity)).trans (le_of_eq ?_)
          rw [Real.sqrt_div' _ hL0.le]
  -- T3.
  have T3 : a * √S3 ≤ 1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    have ha : a ≤ √(κ * x / W) := Real.sqrt_le_sqrt (by
      rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
    have hS3 : κ * x / W * S3 ≤ (1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W) ^ 2 := by
      have hl : κ * x / W * S3 = 1.4262 ^ 2 * κ * x * (x / 2 + W) / W := by
        simp only [S3]; field_simp
      rw [hl, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW0.le]
      apply div_le_div_of_nonneg_right _ hW0.le
      have hWU : W ≤ x * (1 / U) := by rw [mul_one_div]; exact hWx
      have h1 : κ * x * W ≤ κ * x * (x * (1 / U)) := mul_le_mul_of_nonneg_left hWU (by positivity)
      nlinarith
    calc a * √S3 ≤ √(κ * x / W) * √S3 := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = √(κ * x / W * S3) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ _ := Real.sqrt_le_left (by positivity) |>.2 hS3
  -- Assemble.
  have hS1' : √(S1 x U W) ≤ a := Real.sqrt_le_sqrt hS1
  have hS2'' : √(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) ≤ √P + √R :=
    (Real.sqrt_le_sqrt hS2').trans (hsqrt_add P R hP0 hR0)
  have hfin : W * Ggen x U V q c m β W = x * √(m / (2 * Nat.totient q)) *
      ((β * (1 + Real.log c / L) + h / β) / 2) +
      √(κ * q * x / (2 * Nat.totient q)) * √W * (1 + √(Real.log c) / √L) +
      1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    simp only [Ggen, h, κ, L]
    rw [Real.sqrt_div' _ hW0.le]
    generalize √(m / (2 * (Nat.totient q : ℝ))) = s8 at *
    generalize √(kap1 x U V * q * x / (2 * Nat.totient q)) = s3 at *
    generalize √(kap1 x U V * (1 / 2 + 1 / U)) = s4 at *
    generalize √(Real.log (W / c)) = sL at *
    generalize H2 (x / (W * U)) = HH at *
    field_simp
    ring
  rw [hfin]
  calc √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) + √S3)
      ≤ a * (√P + √R + √S3) := by
        gcongr
    _ = a * √P + a * √R + a * √S3 := by ring
    _ ≤ _ := by linarith


set_option maxHeartbeats 2000000 in
omit [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius] in
/-- Integrating `Ggen` over `[A, x/U]` (`V ≤ A` enters only through `κ₁ = kap1 x U V`). -/
theorem integral_Ggen_le' {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    {A : ℝ} (hV : 0 < A) (hVU : A ≤ x / U) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m)
    (hcV : c * rexp 1 ≤ A) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (Ggen x U V q c m β) volume A (x / U) ∧
    ∫ W in A..x / U, Ggen x U V q c m β W ≤
      x * √(m / (2 * Nat.totient q)) * β / 2 * (Real.log (x / (U * A)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (A / c)))) +
      x * √(m / (2 * Nat.totient q)) / (2 * β) *
        (0.15107 * Real.log (x / (U * A)) + 0.0231 + 2 * zeta3 * √(x / A) / U) +
      √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √A) := by
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hc0 : 0 < c := by linarith
  have h2q : c < A := by nlinarith
  have hpos : ∀ W ∈ Set.uIcc A (x / U), 0 < W := fun W hW => by
    rw [Set.uIcc_of_le hVU] at hW; exact lt_of_lt_of_le hV hW.1
  have hLpos : ∀ W ∈ Set.uIcc A (x / U), 0 < Real.log (W / c) := fun W hW => by
    rw [Set.uIcc_of_le hVU] at hW
    exact Real.log_pos (by rw [one_lt_div (by positivity)]; linarith [hW.1])
  set c1 := x * √(m / (2 * Nat.totient q)) * β / 2
  set c2 := x * √(m / (2 * Nat.totient q)) / (2 * β)
  set c3 := √(kap1 x U V * q * x / (2 * Nat.totient q))
  set c4 := 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U))
  -- The seven pieces.
  set f1 : ℝ → ℝ := fun W => 1 / W
  set f2 : ℝ → ℝ := fun W => 1 / (W * Real.log (W / c))
  set f3 : ℝ → ℝ := fun W => H2 (x / (W * U)) / W
  set f4 : ℝ → ℝ := fun W => 1 / (W * √W)
  set f5 : ℝ → ℝ := fun W => √W / W
  set f6 : ℝ → ℝ := fun W => √W / (W * √(Real.log (W / c)))
  have hcl : ContinuousOn (fun W => Real.log (W / c)) (Set.uIcc A (x / U)) :=
    ContinuousOn.log (continuousOn_id.div_const _) fun W hW => (div_pos (hpos W hW) (by positivity)).ne'
  have hsq : ContinuousOn (fun W : ℝ => √W) (Set.uIcc A (x / U)) :=
    Real.continuous_sqrt.continuousOn
  have i1 : IntervalIntegrable f1 volume A (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div continuousOn_id fun W hW => (hpos W hW).ne')
  have i2 : IntervalIntegrable f2 volume A (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div (continuousOn_id.mul hcl) fun W hW =>
      (mul_pos (hpos W hW) (hLpos W hW)).ne')
  obtain ⟨i3, I3⟩ := integral_H2_comp hx hU0 hV hVU
  have i4 : IntervalIntegrable f4 volume A (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div (continuousOn_id.mul hsq) fun W hW =>
      (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hpos W hW))).ne')
  have i5 : IntervalIntegrable f5 volume A (x / U) := ContinuousOn.intervalIntegrable
    (hsq.div continuousOn_id fun W hW => (hpos W hW).ne')
  have i6 : IntervalIntegrable f6 volume A (x / U) := ContinuousOn.intervalIntegrable
    (hsq.div (continuousOn_id.mul (Real.continuous_sqrt.comp_continuousOn hcl)) fun W hW =>
      (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hLpos W hW))).ne')
  have hG : Ggen x U V q c m β = fun W => c1 * f1 W + c1 * Real.log c * f2 W + c2 * f3 W +
      c2 * (zeta3 * √x / U) * f4 W + c3 * f5 W + c3 * √(Real.log c) * f6 W + c4 * f4 W := by
    ext W; rfl
  have i3' : IntervalIntegrable f3 volume A (x / U) := i3
  have I3' : ∫ W in A..x / U, f3 W ≤ 0.15107 * Real.log (x / (U * A)) + 0.0231 := I3
  have p1 := (i1.const_mul c1).add (i2.const_mul (c1 * Real.log c))
  have p2 := p1.add (i3'.const_mul c2)
  have p3 := p2.add (i4.const_mul (c2 * (zeta3 * √x / U)))
  have p4 := p3.add (i5.const_mul c3)
  have p5 := p4.add (i6.const_mul (c3 * √(Real.log c)))
  have iG : IntervalIntegrable (Ggen x U V q c m β) volume A (x / U) := by
    rw [hG]; exact p5.add (i4.const_mul c4)
  refine ⟨iG, ?_⟩
  -- Evaluate / bound each piece.
  have J1 : ∫ W in A..x / U, f1 W = Real.log (x / (U * A)) := by
    rw [integral_one_div_of_pos hV (by positivity), div_div, mul_comm (U : ℝ)]
  have J2 : ∫ W in A..x / U, f2 W =
      Real.log (Real.log (x / U / c)) - Real.log (Real.log (A / c)) :=
    integral_inv_mul_log (by positivity) h2q hVU
  have J4 : ∫ W in A..x / U, f4 W ≤ 2 / √A := integral_inv_mul_sqrt_le hV hVU
  have J5 : ∫ W in A..x / U, f5 W ≤ 2 * √(x / U) := by
    rw [intervalIntegral.integral_congr (g := fun W => 1 / √W) fun W hW => by
      have h0 := hpos W hW
      simp only [f5]; rw [div_eq_div_iff h0.ne' (Real.sqrt_pos.2 h0).ne', one_mul,
        Real.mul_self_sqrt h0.le], integral_inv_sqrt hV hVU]
    have := Real.sqrt_nonneg A; linarith
  have J6 : ∫ W in A..x / U, f6 W ≤
      2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)) := by
    rw [intervalIntegral.integral_congr (g := fun W => 1 / (√W * √(Real.log (W / c))))
      fun W hW => by
        have h0 := hpos W hW
        have h1 := Real.sqrt_pos.2 (hLpos W hW)
        simp only [f6]
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
          ← mul_assoc, Real.mul_self_sqrt h0.le]]
    exact integral_inv_sqrt_log_le hc0 hcV hVU
  rw [hG]
  rw [intervalIntegral.integral_add p5 (i4.const_mul c4), intervalIntegral.integral_add p4
    (i6.const_mul _), intervalIntegral.integral_add p3 (i5.const_mul c3),
    intervalIntegral.integral_add p2 (i4.const_mul _), intervalIntegral.integral_add p1
    (i3'.const_mul c2), intervalIntegral.integral_add (i1.const_mul c1) (i2.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [J1, J2]
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := Real.sqrt_nonneg _
  have hc4 : 0 ≤ c4 := by have := Real.sqrt_nonneg (kap1 x U V * (1 / 2 + 1 / U)); positivity
  have hz : 0 ≤ zeta3 * √x / U := by have := zeta3_nonneg; positivity
  have e4 : zeta3 * √x / U * (2 / √A) = 2 * zeta3 * √(x / A) / U := by
    rw [Real.sqrt_div' _ hV.le]; ring
  have K3 := mul_le_mul_of_nonneg_left I3' hc2
  have K4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J4 hz) hc2
  have K5 := mul_le_mul_of_nonneg_left J5 hc3
  have K6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J6 (Real.sqrt_nonneg
    (Real.log c))) hc3
  have K7 := mul_le_mul_of_nonneg_left J4 hc4
  rw [e4] at K4
  nlinarith [K3, K4, K5, K6, K7]


omit [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius] in
/-- `integral_Ggen_le'` with `A = V`. -/
theorem integral_Ggen_le {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hV : 0 < (V : ℝ)) (hVU : (V : ℝ) ≤ x / U) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m)
    (hcV : c * rexp 1 ≤ V) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (Ggen x U V q c m β) volume V (x / U) ∧
    ∫ W in (V : ℝ)..x / U, Ggen x U V q c m β W ≤
      x * √(m / (2 * Nat.totient q)) * β / 2 * (Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) +
      x * √(m / (2 * Nat.totient q)) / (2 * β) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 + 2 * zeta3 * √(x / V) / U) +
      √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V) :=
  integral_Ggen_le' hx hq hU hV hVU hc1 hm hcV hβ

/-- `pointwise_gen'` with `A = V`. -/
theorem pointwise_gen {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m) (hcV : c * rexp 1 ≤ V)
    (hS2gen : ∀ W ∈ Set.Icc (V : ℝ) (x / U), S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (m * x / (Nat.totient q * Real.log (W / c)) + q / Nat.totient q * (W / Real.log (W / c))) *
        logSqSum (max V (W / 2)) W)
    {β : ℝ} (hβ : 0 < β) {W : ℝ} (hW : W ∈ Set.Icc (V : ℝ) (x / U)) :
    √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * Ggen x U V q c m β W :=
  pointwise_gen' hq hx hU hV le_rfl hc1 hm hcV hS2gen hβ hW

set_option maxHeartbeats 2000000 in
/-- **Type II total, general form** (see the module docstring). -/
theorem typeII_gen {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m)
    (hcV : c * rexp 1 ≤ V)
    (hS2gen : ∀ W ∈ Set.Icc (V : ℝ) (x / U), S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (m * x / (Nat.totient q * Real.log (W / c)) + q / Nat.totient q * (W / Real.log (W / c))) *
        logSqSum (max V (W / 2)) W) :
    ‖typeII α x U V‖ ≤
      4 * x * √(m / (2 * Nat.totient q)) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 + 2 * zeta3 * √(x / V) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hV0 : (0 : ℝ) < V := by linarith
  have hV2 : 2 ≤ V := by exact_mod_cast (show (2 : ℝ) ≤ V by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hκ : 0 ≤ kap1 x U V := by unfold kap1; have := zeta3_nonneg; positivity
  have hζ := zeta3_nonneg
  set φ := (Nat.totient q : ℝ)
  set Λ₀ := Real.log (x / (U * V))
  set Φ := Real.log c * (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))
  set B := 0.15107 * Λ₀ + 0.0231 + 2 * zeta3 * √(x / V) / U
  have hRHS3 : 0 ≤ 8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by positivity
  have hRHS2 : 0 ≤ 4 * √(kap1 x U V * q * x / (2 * φ)) * (2 * √(x / U) + √(Real.log c) *
      (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) := by positivity
  have hRHS1 : 0 ≤ 4 * x * √(m / (2 * φ)) * √((Λ₀ + Φ) * B) := by positivity
  rcases hVU.lt_or_eq with hlt | heq
  swap
  · have hint : IntervalIntegrable (Ggen x U V q c m 1) volume V (x / U) := by
      first | (rw [← heq]) | (rw [← heq]; exact IntervalIntegrable.refl)
    have h := norm_typeII_le' α hx hU hV2 hVU hint (fun W hW =>
      pointwise_gen hq hx hU hV hc1 hm hcV hS2gen one_pos hW)
    rw [← heq, intervalIntegral.integral_same, mul_zero] at h
    linarith
  have hΛ : 0 < Λ₀ := Real.log_pos (by
    rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hU0] at hlt; linarith)
  have hL1 : 1 ≤ Real.log (V / c) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hc0]; linarith
  have hΦ : 0 ≤ Φ := by
    refine mul_nonneg hlc (sub_nonneg.2 (Real.log_le_log (by linarith)
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hVU hc0.le))))
  set A := Λ₀ + Φ
  have hA : 0 < A := by linarith
  have hB : 0 < B := by positivity
  set β := √(B / A)
  have hβ : 0 < β := Real.sqrt_pos.2 (div_pos hB hA)
  obtain ⟨iG, IG⟩ := integral_Ggen_le hx hq hU hV0 hVU hc1 hm hcV hβ
  have h := norm_typeII_le' α hx hU hV2 hVU iG (fun W hW =>
    pointwise_gen hq hx hU hV hc1 hm hcV hS2gen hβ hW)
  refine h.trans ((mul_le_mul_of_nonneg_left IG (by norm_num)).trans (le_of_eq ?_))
  have hsA : 0 < √A := Real.sqrt_pos.2 hA
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  have hβe : β = √B / √A := Real.sqrt_div' _ hA.le
  rw [hβe, Real.sqrt_mul hA.le]
  have hAA : √A * √A = A := Real.mul_self_sqrt hA.le
  have hBB : √B * √B = B := Real.mul_self_sqrt hB.le
  have balance : ∀ K a b : ℝ, 0 < a → 0 < b →
      4 * (K * (b / a) / 2 * (a * a) + K / (2 * (b / a)) * (b * b)) = 4 * K * (a * b) := by
    intro K a b ha hb; field_simp; ring
  have hbal := balance (x * √(m / (2 * φ))) (√A) (√B) hsA hsB
  rw [hAA, hBB] at hbal
  linear_combination hbal


set_option maxHeartbeats 2000000 in
omit [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius] in
/-- The bound on `S₂` from (5.56)(ii) used for [H, (6.32)]: with `ε₁ = x/2UQ`,
`c' = |δ|q(1+ε₁)/4`, `L = log(W/c')`, for `|δ| ≥ 8`, `x ≤ Q²`, `W ∈ [V, x/U]`, `c'e ≤ V`:
`S₂ ≤ ((2/|δ|) x/(φL) + (q/φ) W/L) Σ(log p)²`. -/
theorem S2_le_640' {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) {A : ℝ} (hVA : (V : ℝ) ≤ A)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ A)
    {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 / |δ| * x / (Nat.totient q * Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4))) +
        q / Nat.totient q * (W / Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4)))) *
        logSqSum (max V (W / 2)) W := by
  obtain ⟨hAW, hWx⟩ := hW
  have hVW : (V : ℝ) ≤ W := hVA.trans hAW
  replace hcV := hcV.trans hAW
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hδ0 : δ ≠ 0 := by intro h; rw [h, abs_zero] at hδ8; linarith
  have hδp : 0 < |δ| := by linarith
  -- `|δ| q Q ≤ x`, `q ≤ x/8Q ≤ Q/8`.
  have hQ0 : 0 < Q := by
    by_contra hQ; push Not at hQ
    have : 1 / (q * Q) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hq0.le hQ)
    have : |δ / x| ≤ 0 := hδQ.trans this
    rw [abs_div, abs_of_pos hx] at this
    have : 0 < |δ| / x := by positivity
    linarith
  have hδqQ : |δ| * q * Q ≤ x := by
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)] at hδQ; linarith
  have hq8 : q * (8 * Q) ≤ x := by nlinarith
  have hqQ : 8 * q ≤ Q := by
    by_contra h; push Not at h
    nlinarith
  set ε₁ := x / (2 * U * Q)
  have hε : 0 ≤ ε₁ := by positivity
  set c := |δ| * q * (1 + ε₁) / 4
  have hc2 : 2 ≤ c := by
    simp only [c]
    have : 8 * 1 * 1 ≤ |δ| * q * (1 + ε₁) := by
      have := mul_le_mul hδ8 hq1 zero_le_one hδp.le
      nlinarith
    linarith
  have hW0 : 0 < W := by have : (0 : ℝ) < c * rexp 1 := by positivity
                         linarith
  have hcW : c ≤ W := by nlinarith
  have hδqW : |δ| * q < 2 * W := by
    have h0 : 0 ≤ |δ| * q * ε₁ := by positivity
    have : |δ| * q ≤ 4 * c := by simp only [c]; linarith
    have h2c : 2 * c < W := by nlinarith
    linarith
  -- Hypotheses of (5.56).
  have hcond : x / (4 * W) + q ≤ x / (|δ| * q) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : x / (4 * W) * (|δ| * q) ≤ x / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : q * (|δ| * q) ≤ x / 8 := by nlinarith
    nlinarith
  set R := √(W / c)
  have hR2 : R ^ 2 = W / c := Real.sq_sqrt (by positivity)
  have hR1 : 1 ≤ R := by rw [Real.one_le_sqrt, one_le_div (by positivity)]; exact hcW
  have hRW : R ≤ max (V : ℝ) (W / 2) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    have hW2 : 2 ≤ W := le_trans hc2 hcW
    nlinarith
  have hRcond : R ^ 2 ≤ x / (|δ| * q) / (q + x / (4 * W)) := by
    rw [hR2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hqx : (q : ℝ) ≤ x / (8 * Q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hqW : q * W ≤ x * ε₁ / 4 := by
      have := mul_le_mul hqx hWx hW0.le (by positivity)
      refine this.trans (le_of_eq ?_)
      simp only [ε₁]; field_simp; ring
    simp only [c]
    rw [show x / (|δ| * q) * (|δ| * q * (1 + ε₁) / 4) = x * (1 + ε₁) / 4 by field_simp]
    have : W * (q + x / (4 * W)) = q * W + x / 4 := by field_simp
    rw [this]; linarith
  obtain ⟨-, hii⟩ := prop_5_2_4_c hq hcop h2α hx hW0 hδ0 hcond (U' := max (U : ℝ) (x / (2 * W)))
    (le_max_right _ _) (by positivity : (0 : ℝ) ≤ max (V : ℝ) (W / 2))
  have h := hii R hR1 hRW hRcond
  set L := Real.log (W / c)
  have hL : 0 < L := Real.log_pos (by rw [one_lt_div (by positivity)]; nlinarith)
  have hlogR : Real.log R = L / 2 := by simp only [R, L]; rw [Real.log_sqrt (by positivity)]
  rw [hlogR] at h
  have hlss := logSqSum_nonneg (max (V : ℝ) (W / 2)) W
  have hWW' : W - max (V : ℝ) (W / 2) ≤ W / 2 := by have := le_max_right (V : ℝ) (W / 2); linarith
  -- `S₂ ≤ (2q/(φL)) (W/2 + x/|δ|q) Σ`.
  have key : Nat.totient q / q * (L / 2) * S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      Nat.totient q / q * (L / 2) * ((2 / |δ| * x / (Nat.totient q * L) +
        q / Nat.totient q * (W / L)) * logSqSum (max V (W / 2)) W) := by
    calc Nat.totient q / q * (L / 2) * S2 α x (max U (x / (2 * W))) (max V (W / 2)) W
        ≤ (W - max (V : ℝ) (W / 2) + x / (|δ| * q)) * logSqSum (max V (W / 2)) W := h
      _ ≤ (W / 2 + x / (|δ| * q)) * logSqSum (max V (W / 2)) W :=
          mul_le_mul_of_nonneg_right (by linarith) hlss
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_left key (by positivity)


omit [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius] in
/-- `S2_le_640'` with `A = V`. -/
theorem S2_le_640 {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ V)
    {W : ℝ} (hW : W ∈ Set.Icc (V : ℝ) (x / U)) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 / |δ| * x / (Nat.totient q * Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4))) +
        q / Nat.totient q * (W / Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4)))) *
        logSqSum (max V (W / 2)) W :=
  S2_le_640' hq hcop h2α hδQ hδ8 hx hQx hU le_rfl hcV hW

/-- **Type II total, our version of [H, (6.40)]** (`|δ| ≥ 8`, `|δq|` small): with
`c' = |δ|q(1+ε₁)/4`, `ε₁ = x/2UQ`, `Λ₀ = log(x/UV)`, `Φ = log c' (log log(x/Uc') - log log(V/c'))`,
`|S_{II}| ≤ 2x/√(|δ|φ(q)) √((Λ₀ + Φ)(0.60428 Λ₀ + 8κ₀ζ³√(x/V)/U)) + (secondary terms)`.
Requires `c'e ≤ V` (i.e. `|δq| ≤ V/θ` with `θ = e(1+ε₁)/4`; [H] takes `θ ≥ 3e²/8`) and
`x ≤ Q²` ([H] assumes `Q ≥ 2√x`). The main term is [H]'s with `Φ` as in (6.34). -/
theorem typeII_640 {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ V) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeII α x U V‖ ≤
      2 * x / √(|δ| * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  intro c
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hQ0 : 0 < Q := by
    by_contra hQ; push Not at hQ
    have hq0 : (0 : ℝ) < q := by linarith
    have : 1 / (q * Q) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hq0.le hQ)
    have : |δ / x| ≤ 0 := hδQ.trans this
    rw [abs_div, abs_of_pos hx] at this
    have : 0 < |δ| / x := div_pos (by linarith) hx
    linarith
  have hc1 : 1 ≤ c := by
    have h0 : 0 ≤ x / (2 * U * Q) := by positivity
    have : 8 * 1 * 1 ≤ |δ| * q * (1 + x / (2 * U * Q)) :=
      mul_le_mul (mul_le_mul hδ8 hq1 zero_le_one (by linarith)) (by linarith) zero_le_one
        (by positivity)
    simp only [c]; linarith
  have hδp : 0 < |δ| := by linarith
  have hm : 0 < 2 / |δ| := by positivity
  have h := typeII_gen (α := α) hq hx hU hV hVU hc1 hm hcV (fun W hW =>
    S2_le_640 hq hcop h2α hδQ hδ8 hx hQx hU hcV hW)
  refine h.trans (le_of_eq ?_)
  congr 2
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have e1 : √(2 / |δ| / (2 * Nat.totient q)) = 1 / √(|δ| * Nat.totient q) := by
    rw [show 2 / |δ| / (2 * Nat.totient q) = 1 / (|δ| * Nat.totient q) by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_one]
  rw [e1]
  set A := Real.log (x / (U * V)) + Real.log c *
    (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))
  set B := 0.15107 * Real.log (x / (U * V)) + 0.0231 + 2 * zeta3 * √(x / V) / U
  rw [show A * (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U) = 2 ^ 2 * (A * B) by
    simp only [B]; ring, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (A * B),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeIILarge.lean ====

variable [Fact TernaryGoldbach.PlattGRH]

/-!
# Type II total for large `q` [H, §6.2.3, (6.20), (6.38), (6.39)]

For `q` large compared to `V`, [H] splits the `W`-integral at `W₀ = min(max(2θq, V), x/U)`:
on `[V, W₀]` it uses (5.53) and on `[W₀, x/U]` it uses (5.54) as before.

* `norm_typeII_le_split`: `|S_{II}| ≤ 4(∫_V^A G₁ + ∫_A^{x/U} G₂)` for pointwise majorants on the
  two pieces;
* `G53`, `pointwise_53`, `integral_G53_le`: the (5.53) piece, our version of [H, (6.20)];
* **`typeII_split_gen`**: the total, generalising `typeII_gen` (which is the case `A = V`).
-/

open Real Finset MeasureTheory

namespace TernaryGoldbach.MinorArcs

omit [Fact TernaryGoldbach.PlattGRH] in
/-- `∫_a^b dW/(W √W) = 2/√a - 2/√b`. -/
theorem integral_inv_mul_sqrt_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ W in a..b, 1 / (W * √W) = 2 / √a - 2 / √b := by
  have hpos : ∀ W ∈ Set.uIcc a b, 0 < W := by
    intro W hW; rw [Set.uIcc_of_le hab] at hW; exact lt_of_lt_of_le ha hW.1
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun W => -2 / √W)
    (f' := fun W => 1 / (W * √W)) (a := a) (b := b) (fun W hW => by
      have hW := hpos W hW
      have h1 := ((Real.hasDerivAt_sqrt hW.ne').inv (Real.sqrt_pos.2 hW).ne').const_mul (-2)
      convert h1 using 1 <;> try rfl
      have hsq : √W * √W = W := Real.mul_self_sqrt hW.le
      have hsp : (0 : ℝ) < √W := Real.sqrt_pos.2 hW
      field_simp
      try nlinarith [hsq])
    (ContinuousOn.intervalIntegrable (continuousOn_const.div
      (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      fun W hW => (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hpos W hW))).ne'))
  rw [hI]; ring

omit [Fact TernaryGoldbach.PlattGRH] in
/-- `∫_a^b √(log W)/W dW = (2/3)((log b)^{3/2} - (log a)^{3/2})` for `1 < a ≤ b`. -/
theorem integral_sqrt_log_div {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ W in a..b, √(Real.log W) / W =
      2 / 3 * (Real.log b * √(Real.log b) - Real.log a * √(Real.log a)) := by
  have hpos : ∀ W ∈ Set.uIcc a b, 1 < W := by
    intro W hW; rw [Set.uIcc_of_le hab] at hW; exact lt_of_lt_of_le ha hW.1
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun W => 2 / 3 * (Real.log W * √(Real.log W))) (f' := fun W => √(Real.log W) / W)
    (a := a) (b := b) (fun W hW => by
      have hW1 := hpos W hW
      have hW0 : 0 < W := by linarith
      have hL : 0 < Real.log W := Real.log_pos hW1
      have h1 := Real.hasDerivAt_log hW0.ne'
      have h3 := (h1.mul (h1.sqrt hL.ne')).const_mul (2 / 3)
      convert h3 using 1 <;> try rfl
      have hs : 0 < √(Real.log W) := Real.sqrt_pos.2 hL
      have hss : √(Real.log W) * √(Real.log W) = Real.log W := Real.mul_self_sqrt hL.le
      field_simp
      try nlinarith [hss])
    (ContinuousOn.intervalIntegrable ((Real.continuous_sqrt.comp_continuousOn
      (ContinuousOn.log continuousOn_id fun W hW => (by linarith [hpos W hW] : W ≠ 0))).div
        continuousOn_id fun W hW => (by linarith [hpos W hW] : W ≠ 0)))
  rw [hI]; ring

/-- Splitting the `W`-integral of `norm_typeII_le'` at `A ∈ [V, x/U]`. -/
theorem norm_typeII_le_split (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 2 ≤ V)
    {A : ℝ} (hVA : (V : ℝ) ≤ A) (hAU : A ≤ x / U) {G₁ G₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable G₁ volume V A) (h₂ : IntervalIntegrable G₂ volume A (x / U))
    (hb₁ : ∀ W ∈ Set.Icc (V : ℝ) A,
      √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G₁ W)
    (hb₂ : ∀ W ∈ Set.Icc A (x / U),
      √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G₂ W) :
    ‖typeII α x U V‖ ≤ 4 * ((∫ W in (V : ℝ)..A, G₁ W) + ∫ W in A..x / U, G₂ W) := by
  set G : ℝ → ℝ := fun W => if W ≤ A then G₁ W else G₂ W
  have e₁ : Set.EqOn G₁ G (Set.uIoc (V : ℝ) A) := by
    intro W hW; rw [Set.uIoc_of_le hVA] at hW; simp [G, hW.2]
  have e₂ : Set.EqOn G₂ G (Set.uIoc A (x / U)) := by
    intro W hW; rw [Set.uIoc_of_le hAU] at hW; simp [G, not_le.2 hW.1]
  have i₁ : IntervalIntegrable G volume V A := h₁.congr e₁
  have i₂ : IntervalIntegrable G volume A (x / U) := h₂.congr e₂
  have hG := norm_typeII_le' α hx hU hV (hVA.trans hAU) (i₁.trans i₂) (fun W hW => by
    by_cases h : W ≤ A
    · simp only [G, h, ite_true]; exact hb₁ W ⟨hW.1, h⟩
    · simp only [G, h, ite_false]; exact hb₂ W ⟨(not_le.1 h).le, hW.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂] at hG
  have j₁ : ∫ W in (V : ℝ)..A, G W = ∫ W in (V : ℝ)..A, G₁ W :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun W hW => (e₁ hW).symm)
  have j₂ : ∫ W in A..x / U, G W = ∫ W in A..x / U, G₂ W :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun W hW => (e₂ hW).symm)
  rwa [j₁, j₂] at hG

/-- The integrand for the range `[V, W₀]` where (5.53) or (5.57) is used: with `κ = κ₁`,
`L = log W`, `W · G53(W)` bounds `√S₁(√S₂ + √S₃)` when `S₂ ≤ (2M/x + rx/2W + W/2) Σ(log p)²`.
For (5.53), `M = r x²/16q + qx` with `r = max(1, 2ρ)`; for (5.57),
`M = x²/2|δq| + x²/16(1-ρ)Q` and `r = 1/2(1-ρ)`. -/
noncomputable def G53 (x U V : ℝ) (M r W : ℝ) : ℝ :=
  √(kap1 x U V) * √M * (√(Real.log W) / W) +
    √(kap1 x U V) * (√r * x / 2) * (√(Real.log W) / (W * √W)) +
    √(kap1 x U V) * (√x / 2) * (√(Real.log W) / √W) +
    1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (1 / (W * √W))

set_option maxHeartbeats 1000000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- The pointwise bound behind [H, (6.20)]. -/
theorem pointwise_53 {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) {W : ℝ}
    (hW : W ∈ Set.Icc (V : ℝ) (x / U))
    (hS2 : S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * M / x + r * x / (2 * W) + W / 2) * logSqSum (max V (W / 2)) W) :
    √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G53 x U V M r W := by
  obtain ⟨hVW, hWx⟩ := hW
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- `S₁ ≤ κ x/W`.
  set h := H2 (x / (W * U)) + zeta3 * √(x / W) / U
  have hS1 : S1 x U W ≤ x / W * h := by
    refine (S1_bound hx hW0 hU1).trans (le_of_eq ?_)
    simp only [h, zeta3]
    rw [rpow_three_halves _ hx.le, rpow_three_halves _ hW0.le, Real.sqrt_div' _ hW0.le]
    have : 0 < √W := Real.sqrt_pos.2 hW0
    field_simp
  have hh0 : 0 ≤ h := by
    have := H2_nonneg (x / (W * U)); have := zeta3_nonneg; positivity
  have hhk : h ≤ kap1 x U V := by
    simp only [h, kap1]
    have h1 := H2_le (x / (W * U))
    have h2 : √(x / W) ≤ √(x / V) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hx.le (by linarith) hVW)
    have := zeta3_nonneg
    have : zeta3 * √(x / W) / U ≤ zeta3 * √(x / V) / U := by gcongr
    linarith
  set κ := kap1 x U V
  have hκ0 : 0 ≤ κ := hh0.trans hhk
  have hS1' : S1 x U W ≤ κ * x / W := hS1.trans (by
    rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
  -- `S₂ ≤ P₁ + P₂ + P₃`.
  have hW'1 : W / 2 ≤ max (V : ℝ) (W / 2) := le_max_right _ _
  have hlog := logSqSum_le_half (by linarith) hW'1 (W := W)
  set L := Real.log W
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set P₁ := 2 * M / x * (W * L / 2)
  set P₂ := r * x / (2 * W) * (W * L / 2)
  set P₃ := W / 2 * (W * L / 2)
  have hP₁ : 0 ≤ P₁ := by positivity
  have hP₂ : 0 ≤ P₂ := by positivity
  have hP₃ : 0 ≤ P₃ := by positivity
  have hS2' : S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤ P₁ + P₂ + P₃ := by
    refine hS2.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans (le_of_eq ?_))
    simp only [P₁, P₂, P₃, L]; ring
  have hsqrt_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun u v hu hv => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have hS2'' : √(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) ≤ √P₁ + √P₂ + √P₃ :=
    (Real.sqrt_le_sqrt hS2').trans ((hsqrt_add _ _ (by positivity) hP₃).trans
      (by have := hsqrt_add _ _ hP₁ hP₂; linarith))
  set a := √(κ * x / W)
  have ha : √(S1 x U W) ≤ a := Real.sqrt_le_sqrt hS1'
  have hsW : 0 < √W := Real.sqrt_pos.2 hW0
  have hWW : √W * √W = W := Real.mul_self_sqrt hW0.le
  have E1 : a * √P₁ = √κ * √M * √L := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hκ0, ← Real.sqrt_mul (by positivity)]
    congr 1; simp only [P₁]; field_simp
  have E2 : a * √P₂ = √κ * (√r * x / 2) * (√L / √W) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show √κ * (√r * x / 2) * (√L / √W) = √(κ * r * L / W) * (x / 2) by
      rw [Real.sqrt_div' _ hW0.le, Real.sqrt_mul (by positivity), Real.sqrt_mul hκ0]; ring]
    rw [show κ * x / W * P₂ = κ * r * L / W * (x / 2) ^ 2 by simp only [P₂]; field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have E3 : a * √P₃ = √κ * (√x / 2) * (√L * √W) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show √κ * (√x / 2) * (√L * √W) = √(κ * x * L * W) * (1 / 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hκ0]; ring]
    rw [show κ * x / W * P₃ = κ * x * L * W * (1 / 2) ^ 2 by simp only [P₃]; field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  -- The `S₃` term, as in `pointwise_gen`.
  set S3 := (x / (2 * W) + 1) * (1.4262 ^ 2 * W)
  have T3 : a * √S3 ≤ 1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    have hS3 : κ * x / W * S3 ≤ (1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W) ^ 2 := by
      have hl : κ * x / W * S3 = 1.4262 ^ 2 * κ * x * (x / 2 + W) / W := by
        simp only [S3]; field_simp
      rw [hl, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW0.le]
      apply div_le_div_of_nonneg_right _ hW0.le
      have hWU : W ≤ x * (1 / U) := by rw [mul_one_div]; exact hWx
      have h1 : κ * x * W ≤ κ * x * (x * (1 / U)) := mul_le_mul_of_nonneg_left hWU (by positivity)
      nlinarith
    calc a * √S3 = √(κ * x / W * S3) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ _ := Real.sqrt_le_left (by positivity) |>.2 hS3
  have hfin : W * G53 x U V M r W = √κ * √M * √L + √κ * (√r * x / 2) * (√L / √W) +
      √κ * (√x / 2) * (√L * √W) + 1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    simp only [G53, κ, L]
    generalize √(kap1 x U V) = s1 at *
    generalize √(kap1 x U V * (1 / 2 + 1 / U)) = s4 at *
    generalize √(Real.log W) = sL at *
    field_simp
    rw [Real.sq_sqrt hW0.le]
  rw [hfin, ← E1, ← E2, ← E3]
  calc √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) + √S3)
      ≤ a * (√P₁ + √P₂ + √P₃ + √S3) := by gcongr
    _ = a * √P₁ + a * √P₂ + a * √P₃ + a * √S3 := by ring
    _ ≤ _ := by linarith

omit [Fact TernaryGoldbach.PlattGRH] in
/-- [H, §6.2.3]: `∫_V^A √(log W)/W^{3/2} dW ≤ (2/√V)(√(log V) + 1/√(log V))` for `1 < V ≤ A`
(via `√(log W) ≤ √(log V) + (log W - log V)/(2√(log V))` and `∫_V^∞ log(W/V) W^{-3/2} dW = 4/√V`). -/
theorem integral_sqrt_log_div_W32_le {V A : ℝ} (hV : 1 < V) (hVA : V ≤ A) :
    ∫ W in V..A, √(Real.log W) / (W * √W) ≤
      2 * (√(Real.log V) + 1 / √(Real.log V)) / √V := by
  have hV0 : 0 < V := by linarith
  have hlV : 0 < Real.log V := Real.log_pos hV
  set k := √(Real.log V) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 hlV
  have hkk : k * k = Real.log V := Real.mul_self_sqrt hlV.le
  have hpos : ∀ W ∈ Set.uIcc V A, 1 < W := fun W hW => by
    rw [Set.uIcc_of_le hVA] at hW; linarith [hW.1]
  have hW0 : ∀ W ∈ Set.uIcc V A, W ≠ 0 := fun W hW => by linarith [hpos W hW]
  have hsq0 : ∀ W ∈ Set.uIcc V A, √W ≠ 0 := fun W hW =>
    (Real.sqrt_pos.2 (by linarith [hpos W hW])).ne'
  have hsq : ContinuousOn (fun W : ℝ => √W) (Set.uIcc V A) := Real.continuous_sqrt.continuousOn
  have hlogc : ContinuousOn (fun W => Real.log W) (Set.uIcc V A) :=
    ContinuousOn.log continuousOn_id hW0
  have i1 : IntervalIntegrable (fun W => √(Real.log W) / (W * √W)) volume V A :=
    ((Real.continuous_sqrt.comp_continuousOn hlogc).div (continuousOn_id.mul hsq)
      fun W hW => mul_ne_zero (hW0 W hW) (hsq0 W hW)).intervalIntegrable
  have i4 : IntervalIntegrable (fun W => 1 / (W * √W)) volume V A :=
    (continuousOn_const.div (continuousOn_id.mul hsq)
      fun W hW => mul_ne_zero (hW0 W hW) (hsq0 W hW)).intervalIntegrable
  have i6 : IntervalIntegrable (fun W => (Real.log W - Real.log V) / (W * √W)) volume V A :=
    ((hlogc.sub continuousOn_const).div (continuousOn_id.mul hsq)
      fun W hW => mul_ne_zero (hW0 W hW) (hsq0 W hW)).intervalIntegrable
  -- `∫ (log W - log V)/W^{3/2} = G(A) - G(V)`, `G(W) = -2(log W - log V)/√W - 4/√W`.
  have hI6 : ∫ W in V..A, (Real.log W - Real.log V) / (W * √W) =
      (-2 * (Real.log A - Real.log V) / √A - 4 / √A) -
        (-2 * (Real.log V - Real.log V) / √V - 4 / √V) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun W => -2 * (Real.log W - Real.log V) / √W - 4 / √W) (fun W hW => ?_) i6
    have hW := hpos W hW
    have hW0' : 0 < W := by linarith
    have hs : 0 < √W := Real.sqrt_pos.2 hW0'
    have h1 := (((Real.hasDerivAt_log hW0'.ne').sub_const (Real.log V)).const_mul (-2)).div
      (Real.hasDerivAt_sqrt hW0'.ne') hs.ne'
    have h2 := (hasDerivAt_const W (4 : ℝ)).div (Real.hasDerivAt_sqrt hW0'.ne') hs.ne'
    convert h1.sub h2 using 1 <;> try rfl
    all_goals
      first
        | ext x; simp only [Pi.sub_apply, Pi.div_apply]; ring_nf
        | have hss : √W * √W = W := Real.mul_self_sqrt hW0'.le
          field_simp
          try rw [show √W ^ 2 = W from by rw [sq, hss]]
          try ring
  have hmono : ∀ W ∈ Set.Icc V A, √(Real.log W) / (W * √W) ≤
      k * (1 / (W * √W)) + 1 / (2 * k) * ((Real.log W - Real.log V) / (W * √W)) := by
    intro W hW
    have hW1 : 0 < W * √W := mul_pos (by linarith [hW.1]) (Real.sqrt_pos.2 (by linarith [hW.1]))
    have hlW : 0 ≤ Real.log W := Real.log_nonneg (by linarith [hW.1])
    have hsW := Real.sq_sqrt hlW
    have key : √(Real.log W) ≤ k + (Real.log W - Real.log V) / (2 * k) := by
      rw [← sub_nonneg]
      have : k + (Real.log W - Real.log V) / (2 * k) - √(Real.log W) =
          (√(Real.log W) - k) ^ 2 / (2 * k) := by
        field_simp; linear_combination hkk - hsW
      rw [this]; positivity
    calc √(Real.log W) / (W * √W) ≤ (k + (Real.log W - Real.log V) / (2 * k)) / (W * √W) :=
          div_le_div_of_nonneg_right key hW1.le
      _ = _ := by ring
  have hJ := intervalIntegral.integral_mono_on hVA i1 ((i4.const_mul k).add (i6.const_mul _)) hmono
  rw [intervalIntegral.integral_add (i4.const_mul k) (i6.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_mul_sqrt_eq hV0 hVA, hI6] at hJ
  refine hJ.trans ?_
  have hA0 : 0 < √A := Real.sqrt_pos.2 (by linarith)
  have hsV : 0 < √V := Real.sqrt_pos.2 hV0
  have hlA : Real.log V ≤ Real.log A := Real.log_le_log hV0 hVA
  have t1 : 0 ≤ k * (2 / √A) := by positivity
  have t2 : 0 ≤ 1 / (2 * k) * (2 * (Real.log A - Real.log V) / √A + 4 / √A) := by
    have : 0 ≤ Real.log A - Real.log V := by linarith
    positivity
  have e : 2 * (k + 1 / k) / √V = k * (2 / √V) + 1 / (2 * k) * (4 / √V) := by
    field_simp; ring
  rw [e]
  have e2 : k * (2 / √V - 2 / √A) + 1 / (2 * k) * (-2 * (Real.log A - Real.log V) / √A - 4 / √A -
      (-2 * (Real.log V - Real.log V) / √V - 4 / √V)) =
      k * (2 / √V) + 1 / (2 * k) * (4 / √V) - k * (2 / √A) -
        1 / (2 * k) * (2 * (Real.log A - Real.log V) / √A + 4 / √A) := by ring
  rw [e2]; linarith

set_option maxHeartbeats 1000000 in
omit [Fact TernaryGoldbach.PlattGRH] in
/-- Integrating `G53` over `[V, A]`: with `κ = κ₁`, `M = r x²/16q + qx`, `L_A = log A`,
`∫ ≤ √κ (√M (2/3)(L_A^{3/2} - L_V^{3/2}) + √r x (√L_V + 1/√L_V)/√V + √(xA) √L_A) + c₄(2/√V - 2/√A)`. -/
theorem integral_G53_le {x : ℝ} (hx : 0 < x) (U V : ℝ) (M : ℝ) {r : ℝ} (_hr : 0 ≤ r) {A : ℝ}
    (hV : 1 < V) (hVA : V ≤ A) :
    IntervalIntegrable (G53 x U V M r) volume V A ∧
    ∫ W in V..A, G53 x U V M r W ≤
      √(kap1 x U V) * (√M * (2 / 3 *
        (Real.log A * √(Real.log A) - Real.log V * √(Real.log V))) +
        √r * x * (√(Real.log V) + 1 / √(Real.log V)) / √V + √x * √(Real.log A) * √A) +
      1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V - 2 / √A) := by
  have hV0 : 0 < V := by linarith
  have hpos : ∀ W ∈ Set.uIcc V A, 1 < W := fun W hW => by
    rw [Set.uIcc_of_le hVA] at hW; linarith [hW.1]
  have hW0 : ∀ W ∈ Set.uIcc V A, W ≠ 0 := fun W hW => by linarith [hpos W hW]
  have hsq0 : ∀ W ∈ Set.uIcc V A, √W ≠ 0 := fun W hW =>
    (Real.sqrt_pos.2 (by linarith [hpos W hW])).ne'
  have hlog : ContinuousOn (fun W => √(Real.log W)) (Set.uIcc V A) :=
    Real.continuous_sqrt.comp_continuousOn (ContinuousOn.log continuousOn_id hW0)
  have hsq : ContinuousOn (fun W : ℝ => √W) (Set.uIcc V A) := Real.continuous_sqrt.continuousOn
  set g1 : ℝ → ℝ := fun W => √(Real.log W) / W
  set g2 : ℝ → ℝ := fun W => √(Real.log W) / (W * √W)
  set g3 : ℝ → ℝ := fun W => √(Real.log W) / √W
  set g4 : ℝ → ℝ := fun W => 1 / (W * √W)
  set g5 : ℝ → ℝ := fun W => 1 / √W
  have i1 : IntervalIntegrable g1 volume V A :=
    (hlog.div continuousOn_id hW0).intervalIntegrable
  have i2 : IntervalIntegrable g2 volume V A :=
    (hlog.div (continuousOn_id.mul hsq) fun W hW => mul_ne_zero (hW0 W hW) (hsq0 W hW)).intervalIntegrable
  have i3 : IntervalIntegrable g3 volume V A := (hlog.div hsq hsq0).intervalIntegrable
  have i4 : IntervalIntegrable g4 volume V A := (continuousOn_const.div (continuousOn_id.mul hsq)
    fun W hW => mul_ne_zero (hW0 W hW) (hsq0 W hW)).intervalIntegrable
  have i5 : IntervalIntegrable g5 volume V A :=
    (continuousOn_const.div hsq hsq0).intervalIntegrable
  set κ := kap1 x U V
  set c1 := √κ * √M
  set c2 := √κ * (√r * x / 2)
  set c3 := √κ * (√x / 2)
  set c4 := 1.4262 * x * √(κ * (1 / 2 + 1 / U))
  have hG : G53 x U V M r = fun W => c1 * g1 W + c2 * g2 W + c3 * g3 W + c4 * g4 W := by
    ext W; rfl
  have p1 := ((i1.const_mul c1).add (i2.const_mul c2)).add (i3.const_mul c3)
  have iG : IntervalIntegrable (G53 x U V M r) volume V A := by
    rw [hG]; exact p1.add (i4.const_mul c4)
  refine ⟨iG, ?_⟩
  have hLA : 0 ≤ √(Real.log A) := Real.sqrt_nonneg _
  have hmono : ∀ W ∈ Set.Icc V A, √(Real.log W) ≤ √(Real.log A) := fun W hW =>
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith [hW.1]) hW.2)
  have J1 := integral_sqrt_log_div hV hVA
  have J2 : ∫ W in V..A, g2 W ≤ 2 * (√(Real.log V) + 1 / √(Real.log V)) / √V :=
    integral_sqrt_log_div_W32_le hV hVA
  have J3 : ∫ W in V..A, g3 W ≤ √(Real.log A) * (2 * √A) := by
    calc ∫ W in V..A, g3 W ≤ ∫ W in V..A, √(Real.log A) * g5 W := by
          refine intervalIntegral.integral_mono_on hVA i3 (i5.const_mul _) fun W hW => ?_
          simp only [g3, g5]; rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hmono W hW) (Real.sqrt_nonneg _)
      _ = √(Real.log A) * (2 * √A - 2 * √V) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sqrt hV0 hVA]
      _ ≤ _ := by
          have : 0 ≤ √V := Real.sqrt_nonneg _
          nlinarith
  have J4 := integral_inv_mul_sqrt_eq hV0 hVA
  rw [hG, intervalIntegral.integral_add p1 (i4.const_mul c4),
    intervalIntegral.integral_add ((i1.const_mul c1).add (i2.const_mul c2)) (i3.const_mul c3),
    intervalIntegral.integral_add (i1.const_mul c1) (i2.const_mul c2)]
  simp only [intervalIntegral.integral_const_mul]
  have hg4 : ∫ W in V..A, g4 W = 2 / √V - 2 / √A := J4
  have hg1 : ∫ W in V..A, g1 W =
      2 / 3 * (Real.log A * √(Real.log A) - Real.log V * √(Real.log V)) := J1
  rw [hg4, hg1]
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  have K2 := mul_le_mul_of_nonneg_left J2 hc2
  have K3 := mul_le_mul_of_nonneg_left J3 hc3
  have e2 : c2 * (2 * (√(Real.log V) + 1 / √(Real.log V)) / √V) =
      √κ * (√r * x * (√(Real.log V) + 1 / √(Real.log V)) / √V) := by
    simp only [c2]; ring
  have e3 : c3 * (√(Real.log A) * (2 * √A)) = √κ * (√x * √(Real.log A) * √A) := by
    simp only [c3]; ring
  rw [e2] at K2; rw [e3] at K3
  have : c1 * (2 / 3 * (Real.log A * √(Real.log A) - Real.log V * √(Real.log V))) =
      √κ * (√M *
        (2 / 3 * (Real.log A * √(Real.log A) - Real.log V * √(Real.log V)))) := by
    simp only [c1]; ring
  nlinarith

set_option maxHeartbeats 2000000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **Type II total, split form** (generalising `typeII_gen`, the case `A = V`): an `S₂`-bound
of the shape of (5.53)/(5.57) (see `G53`) on `[V, A]`, and the `typeII_gen` hypothesis on `[A, x/U]`.
With `Λ_A = log(x/UA)`, `Φ_A = log c (log log(x/Uc) - log log(A/c))`, the main term is
`4x√(m/2φ) √((Λ_A + Φ_A)(0.15107 Λ_A + 2κ₀ζ³√(x/A)/U))`; the (5.53)-range contributes
`4√κ₁ (√M (2/3)((log A)^{3/2} - (log V)^{3/2}) + √r x √log A/√V + √(xA) √log A)`
(our version of [H, (6.20)]). -/
theorem typeII_split_gen {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) {A : ℝ} (hVA : (V : ℝ) ≤ A) (hAU : A ≤ x / U) {M r : ℝ} (hM : 0 ≤ M)
    (hr : 0 ≤ r)
    (hS2a : ∀ W ∈ Set.Icc (V : ℝ) A, S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * M / x + r * x / (2 * W) + W / 2) * logSqSum (max V (W / 2)) W)
    {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m) (hcA : c * rexp 1 ≤ A)
    (hS2gen : ∀ W ∈ Set.Icc A (x / U), S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (m * x / (Nat.totient q * Real.log (W / c)) + q / Nat.totient q * (W / Real.log (W / c))) *
        logSqSum (max V (W / 2)) W) :
    ‖typeII α x U V‖ ≤
      4 * x * √(m / (2 * Nat.totient q)) * √((Real.log (x / (U * A)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (A / c)))) *
        (0.15107 * Real.log (x / (U * A)) + 0.0231 + 2 * zeta3 * √(x / A) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      4 * (√(kap1 x U V) * (√M * (2 / 3 *
        (Real.log A * √(Real.log A) - Real.log V * √(Real.log V))) +
        √r * x * (√(Real.log V) + 1 / √(Real.log V)) / √V + √x * √(Real.log A) * √A)) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hV0 : (0 : ℝ) < V := by linarith
  have hV2 : 2 ≤ V := by exact_mod_cast (show (2 : ℝ) ≤ V by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hc0 : 0 < c := by linarith
  have hA0 : 0 < A := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hκ : 0 ≤ kap1 x U V := by unfold kap1; have := zeta3_nonneg; positivity
  have hζ := zeta3_nonneg
  set φ := (Nat.totient q : ℝ)
  set Λ₀ := Real.log (x / (U * A))
  set Φ := Real.log c * (Real.log (Real.log (x / U / c)) - Real.log (Real.log (A / c)))
  set B := 0.15107 * Λ₀ + 0.0231 + 2 * zeta3 * √(x / A) / U
  set c4 := 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U))
  set R53 := √(kap1 x U V) * (√M * (2 / 3 *
    (Real.log A * √(Real.log A) - Real.log V * √(Real.log V))) +
    √r * x * (√(Real.log V) + 1 / √(Real.log V)) / √V + √x * √(Real.log A) * √A)
  have hc4 : 0 ≤ c4 := by positivity
  have hRHS2 : 0 ≤ 4 * √(kap1 x U V * q * x / (2 * φ)) * (2 * √(x / U) + √(Real.log c) *
      (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) := by positivity
  have hRHS1 : 0 ≤ 4 * x * √(m / (2 * φ)) * √((Λ₀ + Φ) * B) := by positivity
  obtain ⟨i53, I53⟩ := integral_G53_le hx (U : ℝ) (V : ℝ) M hr (by linarith : (1 : ℝ) < V) hVA
  have hb₁ : ∀ W ∈ Set.Icc (V : ℝ) A,
      √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G53 x U V M r W := fun W hW =>
    pointwise_53 hq hx hU hV hM hr ⟨hW.1, hW.2.trans hAU⟩ (hS2a W hW)
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  have h53 : 4 * (∫ W in (V : ℝ)..A, G53 x U V M r W) ≤ 4 * R53 + 8 * c4 / √V - 8 * c4 / √A := by
    have := mul_le_mul_of_nonneg_left I53 (by norm_num : (0 : ℝ) ≤ 4)
    refine this.trans (le_of_eq ?_)
    simp only [R53, c4]; ring
  have hfin : 8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V = 8 * c4 / √V := by
    simp only [c4]; ring
  rw [hfin]
  rcases hAU.lt_or_eq with hlt | heq
  swap
  · -- Degenerate upper range.
    have hint : IntervalIntegrable (Ggen x U V q c m 1) volume A (x / U) := by
      rw [← heq]
    have h := norm_typeII_le_split α hx hU hV2 hVA hAU i53 hint hb₁ (fun W hW =>
      pointwise_gen' hq hx hU hV hVA hc1 hm hcA hS2gen one_pos hW)
    rw [← heq, intervalIntegral.integral_same, add_zero] at h
    have : 0 ≤ 8 * c4 / √A := by positivity
    linarith
  have hΛ : 0 < Λ₀ := Real.log_pos (by
    rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hU0] at hlt; linarith)
  have hL1 : 1 ≤ Real.log (A / c) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hc0]; linarith
  have hΦ : 0 ≤ Φ := by
    refine mul_nonneg hlc (sub_nonneg.2 (Real.log_le_log (by linarith)
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hAU hc0.le))))
  set A' := Λ₀ + Φ
  have hA' : 0 < A' := by linarith
  have hB : 0 < B := by positivity
  set β := √(B / A')
  have hβ : 0 < β := Real.sqrt_pos.2 (div_pos hB hA')
  obtain ⟨iG, IG⟩ := integral_Ggen_le' hx hq hU hA0 hAU hc1 hm hcA hβ (V := V)
  have h := norm_typeII_le_split α hx hU hV2 hVA hAU i53 iG hb₁ (fun W hW =>
    pointwise_gen' hq hx hU hV hVA hc1 hm hcA hS2gen hβ hW)
  have hsA' : 0 < √A' := Real.sqrt_pos.2 hA'
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  have hβe : β = √B / √A' := Real.sqrt_div' _ hA'.le
  have hAA : √A' * √A' = A' := Real.mul_self_sqrt hA'.le
  have hBB : √B * √B = B := Real.mul_self_sqrt hB.le
  have balance : ∀ K a b : ℝ, 0 < a → 0 < b →
      4 * (K * (b / a) / 2 * (a * a) + K / (2 * (b / a)) * (b * b)) = 4 * K * (a * b) := by
    intro K a b ha hb; field_simp; ring
  have hbal := balance (x * √(m / (2 * φ))) (√A') (√B) hsA' hsB
  rw [hAA, hBB] at hbal
  have IG' : ∫ W in A..x / U, Ggen x U V q c m β W ≤
      x * √(m / (2 * φ)) * β / 2 * A' + x * √(m / (2 * φ)) / (2 * β) * B +
      √(kap1 x U V * q * x / (2 * φ)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √A) := IG
  have IG4 := mul_le_mul_of_nonneg_left IG' (by norm_num : (0 : ℝ) ≤ 4)
  rw [← hβe] at hbal
  rw [Real.sqrt_mul hA'.le]
  have e2 : 4 * (1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √A)) = 8 * c4 / √A := by
    simp only [c4]; ring
  linarith [hbal, e2, h53, IG4, h]

variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **Type II total, all of `[V, x/U]` in the (5.53)/(5.57) regime** (used for [H, (6.39)]). -/
theorem typeII_top {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hS2a : ∀ W ∈ Set.Icc (V : ℝ) (x / U), S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * M / x + r * x / (2 * W) + W / 2) * logSqSum (max V (W / 2)) W) :
    ‖typeII α x U V‖ ≤
      4 * (√(kap1 x U V) * (√M * (2 / 3 *
        (Real.log (x / U) * √(Real.log (x / U)) - Real.log V * √(Real.log V))) +
        √r * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (x / U)) * √(x / U))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hV2 : 2 ≤ V := by exact_mod_cast (show (2 : ℝ) ≤ V by linarith)
  obtain ⟨i53, I53⟩ := integral_G53_le hx (U : ℝ) (V : ℝ) M hr (by linarith : (1 : ℝ) < V) hVU
  have h := norm_typeII_le' α hx hU hV2 hVU i53 fun W hW => pointwise_53 hq hx hU hV hM hr hW
    (hS2a W hW)
  have hA : 0 < √(x / U) := Real.sqrt_pos.2 (by linarith)
  have hc4 : 0 ≤ 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) := by positivity
  have : 0 ≤ 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √(x / U)) := by positivity
  have e : 8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V =
      4 * (1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V)) := by ring
  rw [e]
  nlinarith

omit [Fact TernaryGoldbach.PlattGRH] in
/-- (5.53) in the shape used by `G53`: `M = r x²/16q + qx`, `r = max(1, 2ρ)`. -/
theorem S2_le_53 {α x Q ρ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hqρ : (q : ℝ) ≤ ρ * Q)
    (hx : 0 < x) {U V : ℕ} {W : ℝ} (hV : 0 < (V : ℝ)) (hVW : (V : ℝ) ≤ W) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * (max 1 (2 * ρ) * x ^ 2 / (16 * q) + q * x) / x + max 1 (2 * ρ) * x / (2 * W) + W / 2) *
        logSqSum (max V (W / 2)) W := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hW : 0 < W := by linarith
  have h := prop_5_2_4_a hq hcop hα hρ hρ1 hqρ hx hW (le_max_right _ _) (max_le hVW (by linarith))
    (le_max_right _ _) (U' := max (U : ℝ) (x / (2 * W)))
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp; ring

omit [Fact TernaryGoldbach.PlattGRH] in
/-- (5.57) in the shape used by `G53`: `M = x²/2|δ|q + x²/16(1-ρ)Q`, `r = 1/2(1-ρ)`. -/
theorem S2_le_57 {α x δ Q ρ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hρ1 : ρ < 1)
    (hqρ : (q : ℝ) ≤ ρ * Q) (hx : 0 < x) (hδ0 : δ ≠ 0) {U V : ℕ} {W : ℝ} (hV : 0 < (V : ℝ))
    (hVW : (V : ℝ) ≤ W) (hQ : 0 < Q) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * (x ^ 2 / (2 * |δ| * q) + x ^ 2 / (16 * (1 - ρ) * Q)) / x +
        1 / (2 * (1 - ρ)) * x / (2 * W) + W / 2) * logSqSum (max V (W / 2)) W := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hW : 0 < W := by linarith
  have hδp : 0 < |δ| := abs_pos.2 hδ0
  have h1ρ : 0 < 1 - ρ := by linarith
  have h := prop_5_2_4_d hq hcop h2α hδQ hρ1 hqρ hx hW hδ0 (le_max_right _ _) (le_max_right _ _)
    (U' := max (U : ℝ) (x / (2 * W))) (W' := max (V : ℝ) (W / 2))
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp; ring

omit [Fact TernaryGoldbach.PlattGRH] in
/-- (5.54) in the shape used by `Ggen` (`c = 2q`, `m = 1/4`), on `[A, x/U]` with `A ≥ 2eq`. -/
theorem S2_le_54 {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ}
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) {A : ℝ} (hVA : (V : ℝ) ≤ A)
    (hqA : 2 * q * rexp 1 ≤ A) {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (1 / 4 * x / (Nat.totient q * Real.log (W / (2 * q))) +
        q / Nat.totient q * (W / Real.log (W / (2 * q)))) * logSqSum (max V (W / 2)) W := by
  obtain ⟨hAW, hWx⟩ := hW
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hW0 : 0 < W := by linarith
  have h := prop_5_2_4_e hq hcop hα hx (by nlinarith) (by linarith) (by linarith)
    (le_max_right _ _) (max_le (hVA.trans hAW) (by linarith)) (le_max_right _ _)
    (U' := max (U : ℝ) (x / (2 * W))) (W := W)
  refine h.trans (le_of_eq ?_)
  congr 2
  ring

set_option maxHeartbeats 1000000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **Our version of [H, (6.38)]** (`V ≤ 2θq ≤ x/U`, `θ ≥ e`, any `δ`): (5.53) with `ρ = 1/2`
on `[V, 2θq]`, (5.54) on `[2θq, x/U]`. -/
theorem typeII_638 {α x Q θ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hθ : rexp 1 ≤ θ)
    (hVA : (V : ℝ) ≤ 2 * θ * q) (hAU : 2 * θ * q ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * x * √(1 / 4 / (2 * Nat.totient q)) * √((Real.log (x / (U * (2 * θ * q))) +
        Real.log (2 * q) * (Real.log (Real.log (x / U / (2 * q))) -
          Real.log (Real.log (2 * θ * q / (2 * q))))) *
        (0.15107 * Real.log (x / (U * (2 * θ * q))) + 0.0231 + 2 * zeta3 * √(x / (2 * θ * q)) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      4 * (√(kap1 x U V) * (√(x ^ 2 / (16 * q) + q * x) * (2 / 3 *
        (Real.log (2 * θ * q) * √(Real.log (2 * θ * q)) - Real.log V * √(Real.log V))) +
        x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (2 * θ * q)) * √(2 * θ * q))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have h2qQ : (q : ℝ) ≤ 1 / 2 * Q := by nlinarith
  have hmax : max 1 (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have h := typeII_split_gen (α := α) hq hx hU (by linarith) hVA hAU (r := 1)
    (M := x ^ 2 / (16 * q) + q * x) (by positivity) zero_le_one (fun W hW => by
      have := S2_le_53 hq hcop hα (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h2qQ hx
        (U := U) (by linarith) hW.1
      rwa [hmax, one_mul] at this) (c := 2 * q) (m := 1 / 4) (by linarith) (by norm_num)
    (by nlinarith) (fun W hW => S2_le_54 hq hcop hα hx hV hQ hVA (by nlinarith) hW)
  rw [Real.sqrt_one, one_mul] at h
  exact h

variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **Our version of [H, (6.39)]** (`q ≤ Q`, any `δ`): (5.53) with `ρ = 1` on all of `[V, x/U]`. -/
theorem typeII_639 {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hqQ : (q : ℝ) ≤ Q) (hx : 0 < x) {U V : ℕ}
    (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * (√(kap1 x U V) * (√(x ^ 2 / (8 * q) + q * x) * (2 / 3 *
        (Real.log (x / U) * √(Real.log (x / U)) - Real.log V * √(Real.log V))) +
        √2 * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (x / U)) * √(x / U))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hmax : max 1 (2 * (1 : ℝ)) = 2 := by norm_num
  have e : (2 : ℝ) * x ^ 2 / (16 * q) = x ^ 2 / (8 * q) := by field_simp; ring
  have h := typeII_top (α := α) hq hx hU hV hVU (r := 2) (M := x ^ 2 / (8 * q) + q * x)
    (by positivity) (by norm_num) (fun W hW => by
      have := S2_le_53 hq hcop hα one_pos le_rfl (by linarith) hx (U := U) (by linarith) hW.1
      rwa [hmax, e] at this)
  exact h

set_option maxHeartbeats 1000000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **Our version of [H, (6.41)]** (`|δ| ≥ 8`, `V ≤ θ|δ|q ≤ x/U`, `θ ≥ e(1+ε₁)/4`): (5.57) on
`[V, θ|δq|]`, (5.56) (via `S2_le_640'`) on `[θ|δq|, x/U]`. With `c' = |δ|q(1+ε₁)/4`,
`ε₁ = x/2UQ`. -/
theorem typeII_641 {α x δ Q ρ θ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) (hρ1 : ρ < 1) (hqρ : (q : ℝ) ≤ ρ * Q) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVA : (V : ℝ) ≤ θ * |δ| * q) (hAU : θ * |δ| * q ≤ x / U)
    (hθ : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ θ * |δ| * q) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeII α x U V‖ ≤
      4 * x * √(2 / |δ| / (2 * Nat.totient q)) * √((Real.log (x / (U * (θ * |δ| * q))) +
        Real.log c * (Real.log (Real.log (x / U / c)) -
          Real.log (Real.log (θ * |δ| * q / c)))) *
        (0.15107 * Real.log (x / (U * (θ * |δ| * q))) + 0.0231 + 2 * zeta3 * √(x / (θ * |δ| * q)) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      4 * (√(kap1 x U V) * (√(x ^ 2 / (2 * |δ| * q) + x ^ 2 / (16 * (1 - ρ) * Q)) * (2 / 3 *
        (Real.log (θ * |δ| * q) * √(Real.log (θ * |δ| * q)) - Real.log V * √(Real.log V))) +
        √(1 / (2 * (1 - ρ))) * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (θ * |δ| * q)) * √(θ * |δ| * q))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  intro c
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hδ0 : δ ≠ 0 := by intro h; rw [h, abs_zero] at hδ8; linarith
  have hδp : 0 < |δ| := abs_pos.2 hδ0
  have hQ0 : 0 < Q := by
    by_contra hQ; push Not at hQ
    have hq0 : (0 : ℝ) < q := by linarith
    have : 1 / (q * Q) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hq0.le hQ)
    have : |δ / x| ≤ 0 := hδQ.trans this
    rw [abs_div, abs_of_pos hx] at this
    have : 0 < |δ| / x := div_pos hδp hx
    linarith
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hc1 : 1 ≤ c := by
    have h0 : 0 ≤ x / (2 * U * Q) := by positivity
    have : 8 * 1 * 1 ≤ |δ| * q * (1 + x / (2 * U * Q)) :=
      mul_le_mul (mul_le_mul hδ8 hq1 zero_le_one (by linarith)) (by linarith) zero_le_one
        (by positivity)
    simp only [c]; linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  exact typeII_split_gen (α := α) hq hx hU hV hVA hAU (by positivity) (by positivity)
    (fun W hW => S2_le_57 hq hcop h2α hδQ hρ1 hqρ hx hδ0 (U := U) (by linarith) hW.1 hQ0)
    hc1 (by positivity) hθ (fun W hW => S2_le_640' hq hcop h2α hδQ hδ8 hx hQx hU hVA hθ hW)

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/FirstChoice.lean ====

/-!
# [H, §6.3.1]: the first choice of parameters — tools

* `zeta_three_halves_le`: `ζ(3/2) ≤ 2.77` (so `zeta3 ≤ 27`);
* `typeII_main_le`: the main term of (6.37)/(6.40) at the parameters of (6.49) is at most
  `√(C_{x,t}(log t + 0.002) + log(4t)/2) · √(0.30214 log t + 0.7468)` ([H, (6.60), (6.61)]),
  where `C_{x,t} = log(1 + log 4t/(2 log(9x^{1/3}/(2.004 t))))`.

We write `T = x^{1/3}`.
-/

open Real Finset

namespace TernaryGoldbach.MinorArcs

/-- `n^{-3/2} ≤ 2/√(n-1) - 2/√n` for `n ≥ 2`. -/
theorem rpow_neg_three_halves_le {n : ℝ} (hn : 2 ≤ n) :
    1 / n ^ (3 / 2 : ℝ) ≤ 2 / √(n - 1) - 2 / √n := by
  rw [rpow_three_halves n (by linarith)]
  have ha : 0 < √(n - 1) := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have hab : √(n - 1) ≤ √n := Real.sqrt_le_sqrt (by linarith)
  have ha2 : √(n - 1) ^ 2 = n - 1 := Real.sq_sqrt (by linarith)
  have hb2 : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hn' : n * √n = √n ^ 3 := by rw [pow_succ, hb2]
  rw [hn']
  -- `√(n-1)√n ≤ 2√n³ (√n - √(n-1))`, i.e. `√(n-1)√n (√n + √(n-1)) ≤ 2 √n³`.
  have key : √(n - 1) * √n * (√n + √(n - 1)) ≤ 2 * √n ^ 3 := by nlinarith
  have hdiff : (√n - √(n - 1)) * (√n + √(n - 1)) = 1 := by nlinarith
  nlinarith [mul_pos ha hb]

/-- `ζ(3/2) ≤ 2.77` (`1 + 2^{-3/2} + √2 = 2.7678…`, by telescoping). -/
theorem zeta_three_halves_le : (riemannZeta (3 / 2)).re ≤ 2.77 := by
  rw [zeta_three_halves_eq]
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [f]; positivity
  have h2 : f 2 = 1 / (2 * √2) := by
    simp only [f]; push_cast; rw [rpow_three_halves 2 (by norm_num)]
  have hs2 : √2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2' : 1.4142 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  -- `∑_{n < N} f n + 2/√(N-1) ≤ 1 + f 2 + √2` for `N ≥ 3`.
  have key : ∀ N : ℕ, 3 ≤ N → ∑ n ∈ range N, f n + 2 / √((N : ℝ) - 1) ≤ 1 + f 2 + √2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [sum_range_succ, sum_range_zero, f]
      norm_num
    | succ N hN ih =>
      rw [sum_range_succ]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have := rpow_neg_three_halves_le hN2
      push_cast
      have e : ((N : ℝ) + 1 - 1) = N := by ring
      rw [e]
      simp only [f] at this ih ⊢
      linarith
  have hbound : ∀ N, ∑ n ∈ range N, f n ≤ 1 + f 2 + √2 := by
    intro N
    rcases lt_or_ge N 3 with h | h
    · refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h.le) fun n _ _ => hf0 n).trans ?_
      simp only [sum_range_succ, sum_range_zero, f]; norm_num
    · have := key N h
      have : 0 ≤ 2 / √((N : ℝ) - 1) := by positivity
      linarith
  refine (Real.tsum_le_of_sum_range_le hf0 hbound).trans ?_
  rw [h2]
  have : 1 / (2 * √2) ≤ 0.3536 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem zeta3_le : zeta3 ≤ 27 := by
  unfold zeta3
  have h0 := zeta_three_halves_nonneg
  have h1 := zeta_three_halves_le
  have : (riemannZeta (3 / 2)).re ^ 3 ≤ 2.77 ^ 3 := pow_le_pow_left₀ h0 h1 3
  norm_num at this ⊢
  linarith

/-- `log T ≤ 15 + T/(6·10⁶)` (tangent line at `6·10⁶`, and `log(6·10⁶) ≤ 16`). -/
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

/-- `C_{x,t} = log(1 + log 4t/(2 log(9T/(2.004 t))))` with `T = x^{1/3}` [H, (6.64)]. -/
noncomputable def Cxt (T t : ℝ) : ℝ := Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))))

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

/-- `-log(1 - 1/T) ≤ 2/T` for `T ≥ 2`. -/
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

/-- `log(x/UV) ≤ log(4t)/2 + 2/T` when `UV ≥ (1 - 1/T) x/(2√t)`. -/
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

/-- `log(9T/(2.004t)) ≤ 16 + T/6e6` for `t ≥ 2`. -/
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

/-- `log(V/c) ≥ log(9T/(2.004t)) + 0.00048` for `V ≥ 9T/2 - 1`, `c ≤ 1.0015t`. -/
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

/-- `2/T ≤ 0.0005 · z/(1+z)` when `z ≥ 1/(16 + T/6e6)`, `T ≥ 6e6`. -/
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

/-- `log 4t ≥ 2` for `t ≥ 2`. -/
theorem two_le_log_four_mul {t : ℝ} (ht : 2 ≤ t) : 2 ≤ Real.log (4 * t) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  calc rexp 2 = rexp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2
    _ ≤ 4 * t := by nlinarith

/-- `log(9T/(2.004t)) ≥ 2` for `t ≤ T/3`. -/
theorem two_le_logL {T t : ℝ} (ht : 0 < t) (htT : t ≤ T / 3) :
    2 ≤ Real.log (9 * T / (2.004 * t)) := by
  have hT : 0 < T := by linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  have : rexp 2 ≤ 7.39 := by
    calc rexp 2 = rexp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2
      _ ≤ 7.39 := by norm_num
  refine this.trans ?_
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- **The Type II main term at the parameters of [H, (6.49)]** ([H, (6.60), (6.61)], first
lines). Here `T = x^{1/3} ≥ 6·10⁶`, `2 ≤ t ≤ T/3` (`t = δ₀q`), `t ≤ c ≤ 1.0015 t` (`c = 2q`, resp.
`c = δ₀q(1+ε₁)`), `V ∈ [9T/2 - 1, 9T/2]`, `UV ∈ [(1 - 1/T) x/(2√t), x]`. -/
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
-- ==== MinorArcs/FirstChoiceParams.lean ====

/-!
# [H, (6.49)]: the first choice of parameters

With `T = x^{1/3}`, `t = δ₀q ∈ [2, T/3]`: `U = ⌊T²/(9√t)⌋`, `V = ⌊9T/2⌋`, `Q = 3T²/4`
(so `UV ≈ x/(2√t)`, [H]'s `κ = 1/2`).
-/

open Real

namespace TernaryGoldbach.MinorArcs

/-- `δ₀ = max(2, |δ|/4)`. -/
noncomputable def delta0 (δ : ℝ) : ℝ := max 2 (|δ| / 4)

/-- `U = ⌊T²/(9√t)⌋` [H, (6.49)] (rounded down). -/
noncomputable def U1 (T t : ℝ) : ℕ := ⌊T ^ 2 / (9 * √t)⌋₊

/-- `V = ⌊9T/2⌋` [H, (6.49)] (rounded down). -/
noncomputable def V1 (T : ℝ) : ℕ := ⌊9 * T / 2⌋₊

section
variable {T t : ℝ}

theorem sqrt_mul_self_eq (hT : 0 ≤ T) : T * √T * √T = T ^ 2 := by
  rw [mul_assoc, Real.mul_self_sqrt hT]; ring

theorem U1_real_ge (hT : 6e6 ≤ T) (ht : 0 < t) (htT : t ≤ T / 3) :
    √3 / 9 * (T * √T) ≤ T ^ 2 / (9 * √t) := by
  have hT0 : 0 < T := by linarith
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have h1 : √t ≤ √T / √3 := by
    rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h3 : 0 < √3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc √3 / 9 * (T * √T) * (9 * √t) ≤ √3 / 9 * (T * √T) * (9 * (√T / √3)) := by gcongr
    _ = T * √T * √T := by field_simp
    _ = T ^ 2 := sqrt_mul_self_eq hT0.le

theorem sqrt3_div9 : 0.19245 ≤ √3 / 9 := by
  rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem sqrt_ge_2449 (hT : 6e6 ≤ T) : 2449 ≤ √T := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

/-- `U ≥ 0.1924 T√T`. -/
theorem U1_ge (hT : 6e6 ≤ T) (ht : 0 < t) (htT : t ≤ T / 3) :
    0.1924 * (T * √T) ≤ (U1 T t : ℝ) := by
  have h1 := U1_real_ge hT ht htT
  have h2 := sqrt3_div9
  have h3 := sqrt_ge_2449 hT
  have hfl : T ^ 2 / (9 * √t) - 1 ≤ (U1 T t : ℝ) := by
    unfold U1; have := Nat.lt_floor_add_one (T ^ 2 / (9 * √t)); linarith
  have : 0.00005 * (T * √T) ≥ 1 := by nlinarith
  have : 0.19245 * (T * √T) ≤ √3 / 9 * (T * √T) := by
    have : 0 ≤ T * √T := by positivity
    nlinarith
  linarith

theorem U1_le (ht : 0 < t) : (U1 T t : ℝ) ≤ T ^ 2 / (9 * √t) := by
  unfold U1; exact Nat.floor_le (by positivity)

theorem V1_ge (_hT : 0 < T) : 9 * T / 2 - 1 ≤ (V1 T : ℝ) := by
  unfold V1; have := Nat.lt_floor_add_one (9 * T / 2); linarith

theorem V1_le (hT : 0 < T) : (V1 T : ℝ) ≤ 9 * T / 2 := by
  unfold V1; exact Nat.floor_le (by positivity)

/-- `UV ≤ x/(2√t)`. -/
theorem U1V1_le (hT : 0 < T) (ht : 0 < t) :
    (U1 T t : ℝ) * V1 T ≤ T ^ 3 / (2 * √t) := by
  have h1 := U1_le (T := T) ht
  have h2 := V1_le hT
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  calc (U1 T t : ℝ) * V1 T ≤ T ^ 2 / (9 * √t) * (9 * T / 2) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = T ^ 3 / (2 * √t) := by field_simp

/-- `UV ≥ (1 - 1/T) x/(2√t)`. -/
theorem U1V1_ge (hT : 6e6 ≤ T) (ht : 0 < t) (htT : t ≤ T / 3) :
    (1 - 1 / T) * (T ^ 3 / (2 * √t)) ≤ (U1 T t : ℝ) * V1 T := by
  have hT0 : 0 < T := by linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  set Ur := T ^ 2 / (9 * √t) with hUr
  have hUr0 : 0 < Ur := by positivity
  have hfl : Ur - 1 ≤ (U1 T t : ℝ) := by
    unfold U1; have := Nat.lt_floor_add_one Ur; linarith
  have hV := V1_ge hT0
  have hUrge : 0.19245 * (T * √T) ≤ Ur := (sqrt3_div9.trans le_rfl |> fun h => by
    have := U1_real_ge hT ht htT
    have : 0 ≤ T * √T := by positivity
    nlinarith)
  have h3 := sqrt_ge_2449 hT
  -- `1/Ur ≤ 7/(9T)`.
  have hUrT : 9 * T ≤ 7 * Ur := by nlinarith
  have e : Ur * (9 * T / 2) = T ^ 3 / (2 * √t) := by simp only [hUr]; field_simp
  have hprod : (Ur - 1) * (9 * T / 2 - 1) ≤ (U1 T t : ℝ) * V1 T :=
    mul_le_mul hfl hV (by nlinarith) (Nat.cast_nonneg _)
  -- `(Ur - 1)(9T/2 - 1) ≥ (1 - 1/T) Ur (9T/2)`.
  have key : (1 - 1 / T) * (Ur * (9 * T / 2)) ≤ (Ur - 1) * (9 * T / 2 - 1) := by
    have e2 : (1 - 1 / T) * (Ur * (9 * T / 2)) = Ur * (9 * T / 2) - 9 / 2 * Ur := by
      field_simp
    rw [e2]; nlinarith
  rw [← e]; linarith

/-- `x/U ≤ 9.0001 T√t`. -/
theorem div_U1_le (hT : 6e6 ≤ T) (ht : 0 < t) (htT : t ≤ T / 3) :
    T ^ 3 / (U1 T t : ℝ) ≤ 9.0001 * (T * √t) := by
  have hT0 : 0 < T := by linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hU := U1_ge hT ht htT
  have h3 := sqrt_ge_2449 hT
  have hU0 : 0 < (U1 T t : ℝ) := lt_of_lt_of_le (by positivity) hU
  set Ur := T ^ 2 / (9 * √t) with hUr
  have hfl : Ur - 1 ≤ (U1 T t : ℝ) := by
    unfold U1; have := Nat.lt_floor_add_one Ur; linarith
  have hUrge : 0.19245 * (T * √T) ≤ Ur := by
    have := U1_real_ge hT ht htT; have := sqrt3_div9
    have : 0 ≤ T * √T := by positivity
    nlinarith
  have hUr1 : 1 ≤ 0.00001 * Ur := by nlinarith
  rw [div_le_iff₀ hU0]
  have e : 9 * (T * √t) * Ur = T ^ 3 := by simp only [hUr]; field_simp
  have : 9 * (T * √t) * Ur ≤ 9.0001 * (T * √t) * (U1 T t : ℝ) := by
    have : 0 < T * √t := by positivity
    nlinarith
  linarith

/-- `8 ζ³ √(x/V)/U ≤ 0.2355`. -/
theorem zeta_term_le (hT : 6e6 ≤ T) (ht : 0 < t) (htT : t ≤ T / 3) :
    8 * zeta3 * √(T ^ 3 / V1 T) / U1 T t ≤ 0.2355 := by
  have hT0 : 0 < T := by linarith
  have hU := U1_ge hT ht htT
  have h3 := sqrt_ge_2449 hT
  have hU0 : 0 < (U1 T t : ℝ) := lt_of_lt_of_le (by positivity) hU
  have hV := V1_ge hT0
  have hV0 : 0 < (V1 T : ℝ) := by linarith
  have hζ := zeta3_le
  have hζ0 := zeta3_nonneg
  -- `√(x/V) ≤ 0.4767 T`.
  have h1 : √(T ^ 3 / V1 T) ≤ 0.4767 * T := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hV0]
    nlinarith
  rw [div_le_iff₀ hU0]
  have hsT : 0 < √T := by positivity
  calc 8 * zeta3 * √(T ^ 3 / V1 T) ≤ 8 * 27 * (0.4767 * T) := by gcongr
    _ ≤ 0.2355 * (0.1924 * (T * √T)) := by nlinarith
    _ ≤ 0.2355 * (U1 T t : ℝ) := by gcongr

end

end TernaryGoldbach.MinorArcs


