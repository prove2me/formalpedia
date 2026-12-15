-- Prove2me | Definitions.hex_5a.hex_64.Def_V2T37b_G637Integral_free
-- name    : V2T37b_G637Integral_free
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T09:02:38.857075+00:00
-- url     : https://prove2.me/theorems/5a64c5ff-bf34-5905-bae7-bbd01cf87748
-- title:
--   V2T37b_G637Integral (gamma-free clone: TGRZ_TypeIDefs2_free)
-- statement:
--   Gamma-safe clone of V2T37b_G637Integral: identical body, but the redundant non-gamma Def_Helfgott_MinorTotalNumerics import is removed.
-- source:
--   Automated clone of V2T37b_G637Integral

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3
import Definitions.hex_c6.hex_56.Def_V2T35h_TIIIntegral
import Definitions.hex_f2.hex_14.Def_V2T36d_H2Bound

set_option maxHeartbeats 2000000

open Real Finset MeasureTheory

namespace TernaryGoldbach.MinorArcs

theorem zeta3_nonneg : 0 ≤ zeta3 := by
  unfold zeta3
  have := zeta_three_halves_nonneg
  positivity

theorem integral_G637_le {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hV : 0 < (V : ℝ)) (hVU : (V : ℝ) ≤ x / U) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (G637 x U V q β) volume V (x / U) ∧
    ∫ W in (V : ℝ)..x / U, G637 x U V q β W ≤
      x / √(8 * Nat.totient q) * β / 2 * (Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) +
      x / √(8 * Nat.totient q) / (2 * β) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 + 2 * zeta3 * √(x / V) / U) +
      √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V) := by
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have h2q : 2 * (q : ℝ) < V := by nlinarith
  have hpos : ∀ W ∈ Set.uIcc (V : ℝ) (x / U), 0 < W := fun W hW => by
    rw [Set.uIcc_of_le hVU] at hW; exact lt_of_lt_of_le hV hW.1
  have hLpos : ∀ W ∈ Set.uIcc (V : ℝ) (x / U), 0 < Real.log (W / (2 * q)) := fun W hW => by
    rw [Set.uIcc_of_le hVU] at hW
    exact Real.log_pos (by rw [one_lt_div (by positivity)]; linarith [hW.1])
  set c1 := x / √(8 * Nat.totient q) * β / 2
  set c2 := x / √(8 * Nat.totient q) / (2 * β)
  set c3 := √(kap1 x U V * q * x / (2 * Nat.totient q))
  set c4 := 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U))
  -- The seven pieces.
  set f1 : ℝ → ℝ := fun W => 1 / W
  set f2 : ℝ → ℝ := fun W => 1 / (W * Real.log (W / (2 * q)))
  set f3 : ℝ → ℝ := fun W => H2 (x / (W * U)) / W
  set f4 : ℝ → ℝ := fun W => 1 / (W * √W)
  set f5 : ℝ → ℝ := fun W => √W / W
  set f6 : ℝ → ℝ := fun W => √W / (W * √(Real.log (W / (2 * q))))
  have hcl : ContinuousOn (fun W => Real.log (W / (2 * q))) (Set.uIcc (V : ℝ) (x / U)) :=
    ContinuousOn.log (continuousOn_id.div_const _) fun W hW => (div_pos (hpos W hW) (by positivity)).ne'
  have hsq : ContinuousOn (fun W : ℝ => √W) (Set.uIcc (V : ℝ) (x / U)) :=
    Real.continuous_sqrt.continuousOn
  have i1 : IntervalIntegrable f1 volume V (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div continuousOn_id fun W hW => (hpos W hW).ne')
  have i2 : IntervalIntegrable f2 volume V (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div (continuousOn_id.mul hcl) fun W hW =>
      (mul_pos (hpos W hW) (hLpos W hW)).ne')
  obtain ⟨i3, I3⟩ := integral_H2_comp hx hU0 hV hVU
  have i4 : IntervalIntegrable f4 volume V (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div (continuousOn_id.mul hsq) fun W hW =>
      (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hpos W hW))).ne')
  have i5 : IntervalIntegrable f5 volume V (x / U) := ContinuousOn.intervalIntegrable
    (hsq.div continuousOn_id fun W hW => (hpos W hW).ne')
  have i6 : IntervalIntegrable f6 volume V (x / U) := ContinuousOn.intervalIntegrable
    (hsq.div (continuousOn_id.mul (Real.continuous_sqrt.comp_continuousOn hcl)) fun W hW =>
      (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hLpos W hW))).ne')
  have hG : G637 x U V q β = fun W => c1 * f1 W + c1 * Real.log (2 * q) * f2 W + c2 * f3 W +
      c2 * (zeta3 * √x / U) * f4 W + c3 * f5 W + c3 * √(Real.log (2 * q)) * f6 W + c4 * f4 W := by
    ext W; rfl
  have i3' : IntervalIntegrable f3 volume V (x / U) := i3
  have I3' : ∫ W in (V : ℝ)..x / U, f3 W ≤ 0.15107 * Real.log (x / (U * V)) + 0.0231 := I3
  have p1 := (i1.const_mul c1).add (i2.const_mul (c1 * Real.log (2 * q)))
  have p2 := p1.add (i3'.const_mul c2)
  have p3 := p2.add (i4.const_mul (c2 * (zeta3 * √x / U)))
  have p4 := p3.add (i5.const_mul c3)
  have p5 := p4.add (i6.const_mul (c3 * √(Real.log (2 * q))))
  have iG : IntervalIntegrable (G637 x U V q β) volume V (x / U) := by
    rw [hG]; exact p5.add (i4.const_mul c4)
  refine ⟨iG, ?_⟩
  -- Evaluate / bound each piece.
  have J1 : ∫ W in (V : ℝ)..x / U, f1 W = Real.log (x / (U * V)) := by
    rw [integral_one_div_of_pos hV (by positivity), div_div, mul_comm (U : ℝ)]
  have J2 : ∫ W in (V : ℝ)..x / U, f2 W =
      Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))) :=
    integral_inv_mul_log (by positivity) h2q hVU
  have J4 : ∫ W in (V : ℝ)..x / U, f4 W ≤ 2 / √V := integral_inv_mul_sqrt_le hV hVU
  have J5 : ∫ W in (V : ℝ)..x / U, f5 W ≤ 2 * √(x / U) := by
    rw [intervalIntegral.integral_congr (g := fun W => 1 / √W) fun W hW => by
      have h0 := hpos W hW
      simp only [f5]; rw [div_eq_div_iff h0.ne' (Real.sqrt_pos.2 h0).ne', one_mul,
        Real.mul_self_sqrt h0.le], integral_inv_sqrt hV hVU]
    have := Real.sqrt_nonneg (V : ℝ); linarith
  have J6 : ∫ W in (V : ℝ)..x / U, f6 W ≤
      2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))) := by
    rw [intervalIntegral.integral_congr (g := fun W => 1 / (√W * √(Real.log (W / (2 * q)))))
      fun W hW => by
        have h0 := hpos W hW
        have h1 := Real.sqrt_pos.2 (hLpos W hW)
        simp only [f6]
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
          ← mul_assoc, Real.mul_self_sqrt h0.le]]
    exact integral_inv_sqrt_log_le (by positivity) (by linarith) hVU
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
  have e4 : zeta3 * √x / U * (2 / √V) = 2 * zeta3 * √(x / V) / U := by
    rw [Real.sqrt_div' _ hV.le]; ring
  have K3 := mul_le_mul_of_nonneg_left I3' hc2
  have K4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J4 hz) hc2
  have K5 := mul_le_mul_of_nonneg_left J5 hc3
  have K6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J6 (Real.sqrt_nonneg
    (Real.log (2 * q)))) hc3
  have K7 := mul_le_mul_of_nonneg_left J4 hc4
  rw [e4] at K4
  nlinarith [K3, K4, K5, K6, K7]

end TernaryGoldbach.MinorArcs


