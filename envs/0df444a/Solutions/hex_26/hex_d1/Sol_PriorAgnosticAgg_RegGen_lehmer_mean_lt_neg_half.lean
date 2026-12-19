-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_lehmer_mean_lt_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:09:26.815606+00:00
-- url     : https://prove2.me/submissions/07173df6-ae7e-4492-a070-773733794ac7

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_f7.hex_17.Thm_PriorAgnosticAgg_RegGen_lehmer_mean

universe u

namespace PriorAgnosticAgg
namespace LehNeg

noncomputable def Hpoly (t : ℝ) : ℝ := -t^15/16384 + 7*t^14/4096 - 173*t^13/8192 + 309*t^12/2048 - 11065*t^11/16384 + 7555*t^10/4096 - 9111*t^9/4096 - 4037*t^8/1024 + 24347*t^7/1024 - 6495*t^6/128 + 3537*t^5/64 - 55*t^4/4 - 389*t^3/8 + 77*t^2 - 54*t + 16

set_option maxHeartbeats 2000000 in
lemma Hpoly_pos (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/2) : 0 < Hpoly t := by
  have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ 7516192768 * Y ^ (15:ℕ) + 98247376896 * X * Y ^ (14:ℕ) + 596597800960 * X ^ (2:ℕ) * Y ^ (13:ℕ) + 2231864655872 * X ^ (3:ℕ) * Y ^ (12:ℕ) + 5749728083968 * X ^ (4:ℕ) * Y ^ (11:ℕ) + 10797342523392 * X ^ (5:ℕ) * Y ^ (10:ℕ) + 15253455306752 * X ^ (6:ℕ) * Y ^ (9:ℕ) + 16484110610432 * X ^ (7:ℕ) * Y ^ (8:ℕ) + 13712598718464 * X ^ (8:ℕ) * Y ^ (7:ℕ) + 8756338659584 * X ^ (9:ℕ) * Y ^ (6:ℕ) + 4239785750400 * X ^ (10:ℕ) * Y ^ (5:ℕ) + 1519169430256 * X ^ (11:ℕ) * Y ^ (4:ℕ) + 385986349568 * X ^ (12:ℕ) * Y ^ (3:ℕ) + 64468310776 * X ^ (13:ℕ) * Y ^ (2:ℕ) + 6095746152 * X ^ (14:ℕ) * Y + 222381823 * X ^ (15:ℕ) := by
    intro X Y hX hY; positivity
  have hk := key t (1/2 - t) h0 (by linarith)
  have e : (16384:ℝ) * (Hpoly t - 2) = 7516192768 * (1/2 - t) ^ (15:ℕ) + 98247376896 * t * (1/2 - t) ^ (14:ℕ) + 596597800960 * t ^ (2:ℕ) * (1/2 - t) ^ (13:ℕ) + 2231864655872 * t ^ (3:ℕ) * (1/2 - t) ^ (12:ℕ) + 5749728083968 * t ^ (4:ℕ) * (1/2 - t) ^ (11:ℕ) + 10797342523392 * t ^ (5:ℕ) * (1/2 - t) ^ (10:ℕ) + 15253455306752 * t ^ (6:ℕ) * (1/2 - t) ^ (9:ℕ) + 16484110610432 * t ^ (7:ℕ) * (1/2 - t) ^ (8:ℕ) + 13712598718464 * t ^ (8:ℕ) * (1/2 - t) ^ (7:ℕ) + 8756338659584 * t ^ (9:ℕ) * (1/2 - t) ^ (6:ℕ) + 4239785750400 * t ^ (10:ℕ) * (1/2 - t) ^ (5:ℕ) + 1519169430256 * t ^ (11:ℕ) * (1/2 - t) ^ (4:ℕ) + 385986349568 * t ^ (12:ℕ) * (1/2 - t) ^ (3:ℕ) + 64468310776 * t ^ (13:ℕ) * (1/2 - t) ^ (2:ℕ) + 6095746152 * t ^ (14:ℕ) * (1/2 - t) + 222381823 * t ^ (15:ℕ) := by unfold Hpoly; ring
  rw [← e] at hk
  have := (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 16384)).1 hk
  linarith

lemma Epoly_pos (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1/2) :
    let s := 1 - t / 2
    let Ab := (1 - 2 * t) * s ^ 3 + 2 * t * s ^ 4
    (1 + s ^ 2) ^ 4 * (1 + Ab) ^ 2 < 8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) := by
  intro s Ab
  have hH := Hpoly_pos t h0.le h1
  have e : 8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) - (1 + s ^ 2) ^ 4 * (1 + Ab) ^ 2
      = t ^ 3 * Hpoly t := by
    simp only [s, Ab]; unfold Hpoly; ring
  have : 0 < t ^ 3 * Hpoly t := by positivity
  linarith

lemma chord {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) :
    (s ^ 2) ^ (3/2 + t) ≤ (1 - 2 * t) * s ^ 3 + 2 * t * s ^ 4 := by
  have e1 : (s ^ 2) ^ (3/2 + t) = (s ^ 3) ^ (1 - 2 * t) * (s ^ 4) ^ (2 * t) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_natCast s 3, ← Real.rpow_natCast s 4,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  rw [e1]
  exact Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith) (by positivity)
    (by positivity) (by ring)

lemma lval {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ^ p + y ^ p) / (x ^ (p - 1) + y ^ (p - 1)) = (x + y * (y / x) ^ (p - 1)) / (1 + (y / x) ^ (p - 1)) := by
  have e1 : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  have e2 : y ^ p = y ^ (p - 1) * y := by
    rw [← Real.rpow_add_one hy.ne']; congr 1; ring
  have e3 : (y / x) ^ (p - 1) = y ^ (p - 1) / x ^ (p - 1) := Real.div_rpow hy.le hx.le _
  have hX : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx _
  have hY : 0 < y ^ (p - 1) := Real.rpow_pos_of_pos hy _
  rw [e1, e2, e3]
  field_simp

lemma diag {x p : ℝ} (hx : 0 < x) : (x ^ p + x ^ p) / (x ^ (p - 1) + x ^ (p - 1)) = x := by
  rw [Real.rpow_sub_one hx.ne']
  have : 0 < x ^ p := Real.rpow_pos_of_pos hx _
  field_simp

end LehNeg

/-- **Lehmer means `L_p` with `p < -1/2` are not general-minimax.** -/
theorem RegGen_lehmer_mean_lt_neg_half_aux (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    p < -1/2 → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L := by
  intro L hp
  rcases le_or_gt p (-1) with h | h
  · exact (RegGen_lehmer_mean.{u} p).2.2 h
  set t := -1/2 - p with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t ≤ 1/2 := by rw [ht]; linarith
  set s := 1 - t / 2 with hs
  have s0 : 0 < s := by rw [hs]; linarith
  have s1 : s < 1 := by rw [hs]; linarith
  set W := 1 + s ^ 2 with hW
  have W0 : 0 < W := by positivity
  set x := s ^ 2 / W with hx
  set y := 1 / W with hy
  have x0 : 0 < x := by positivity
  have y0 : 0 < y := by positivity
  clear_value x y W s t
  have hxy : x + y = 1 := by rw [hx, hy, hW]; field_simp; ring
  have s21 : 0 ≤ 1 - s ^ 2 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s) (by linarith : (0:ℝ) ≤ 1 + s); linarith
  have hpar := (RegGen_parity_ge.{u} L (y ^ 2) (x * y) (x ^ 2) (by positivity) (by positivity)
    (by positivity) (by nlinarith [hxy])).2.1
  have r1 : x * y / (y ^ 2 + x * y) = x := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x * y)) * hxy
  have r2 : x * y / (x ^ 2 + x * y) = y := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x * y)) * hxy
  rw [r1, r2] at hpar
  have Lxx : L x x = x := by
    show (if 0 < x ∧ 0 < x then _ else _) = _; rw [if_pos ⟨x0, x0⟩, LehNeg.diag x0]
  have Lyy : L y y = y := by
    show (if 0 < y ∧ 0 < y then _ else _) = _; rw [if_pos ⟨y0, y0⟩, LehNeg.diag y0]
  set A := (y / x) ^ (p - 1) with hA
  have hyx : y / x = (s ^ 2)⁻¹ := by rw [hx, hy]; field_simp
  have hA' : A = (s ^ 2) ^ (3/2 + t) := by
    rw [hA, hyx, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; rw [ht]; ring
  have A0 : 0 < A := by rw [hA']; positivity
  have Lxy : L x y = (x + y * A) / (1 + A) := by
    show (if 0 < x ∧ 0 < y then _ else _) = _; rw [if_pos ⟨x0, y0⟩, LehNeg.lval x0 y0]
  have Lyx : L y x = (x + y * A) / (1 + A) := by
    show (if 0 < y ∧ 0 < x then _ else _) = _; rw [if_pos ⟨y0, x0⟩, add_comm (y ^ p), add_comm (y ^ (p - 1)),
      LehNeg.lval x0 y0]
  rw [Lxx, Lyy, Lxy, Lyx] at hpar
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hpar
  set Ab := (1 - 2 * t) * s ^ 3 + 2 * t * s ^ 4 with hAb
  have hAA : A ≤ Ab := by rw [hA', hAb]; exact LehNeg.chord s0 ht0.le ht1
  have Ab0 : 0 < Ab := lt_of_lt_of_le A0 hAA
  have hE := LehNeg.Epoly_pos t ht0 ht1
  simp only [] at hE
  rw [← hs, ← hAb, ← hW] at hE
  -- 1 - m ≥ (1 + s²Ab)/(W(1+Ab)) ≥ 0
  have e1m : 1 - (x + y * A) / (1 + A) = (1 + s ^ 2 * A) / (W * (1 + A)) := by
    rw [hx, hy, hW]; field_simp; ring
  have hmono : (1 + s ^ 2 * Ab) / (W * (1 + Ab)) ≤ (1 + s ^ 2 * A) / (W * (1 + A)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (Ab - A) * (1 - s ^ 2) := mul_nonneg (by linarith) s21
    nlinarith [W0]
  have hsq : ((1 + s ^ 2 * Ab) / (W * (1 + Ab))) ^ 2 ≤ (1 - (x + y * A) / (1 + A)) ^ 2 := by
    rw [e1m]; exact pow_le_pow_left₀ (by positivity) hmono 2
  have hfin : 1 / 4 < 2 * (x ^ 2 * y ^ 2) + 2 * (x * y) * ((1 + s ^ 2 * Ab) / (W * (1 + Ab))) ^ 2 := by
    have e : 2 * (x ^ 2 * y ^ 2) + 2 * (x * y) * ((1 + s ^ 2 * Ab) / (W * (1 + Ab))) ^ 2 - 1 / 4
        = (8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) - W ^ 4 * (1 + Ab) ^ 2)
          / (4 * W ^ 4 * (1 + Ab) ^ 2) := by
      rw [hx, hy, hW]; field_simp; ring
    have : 0 < (8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) - W ^ 4 * (1 + Ab) ^ 2)
          / (4 * W ^ 4 * (1 + Ab) ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  have hxy0 : 0 ≤ x * y := by positivity
  linarith [mul_le_mul_of_nonneg_left hsq hxy0]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    p < -1/2 → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L :=
  RegGen_lehmer_mean_lt_neg_half_aux.{u} p
