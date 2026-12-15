-- Prove2me | Definitions.hex_9d.hex_6a.Def_HelfNumericBase5
-- name    : HelfNumericBase5
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T08:24:17.50982+00:00
-- url     : https://prove2.me/theorems/9d6ab873-2a09-56a2-99a6-682e4666db5d
-- title:
--   Numeric base without MinorArcTypeSums
-- statement:
--   Numeric coefficients and certificates on WeightedCounting+Smoothings only.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
set_option maxHeartbeats 4000000

namespace TernaryGoldbach.MinorArcs
noncomputable def a1B0 (L : ℝ) : ℝ := 0.15107 * (L - 8.09) + 0.0501

noncomputable def a1F0 (L : ℝ) : ℝ := 1.7882 * Real.log (L - 1.7917) + 0.9549

noncomputable def a1F2 (L : ℝ) : ℝ := 1.7882 * Real.log (2 * L) + 0.9549

/-- The secondary terms of case (a1), divided by `T^{5/2}`. -/

noncomputable def a1G (L : ℝ) : ℝ := Real.log (L - 6.0119) - 0.732

noncomputable def a1SEC (L : ℝ) : ℝ :=
  4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
    0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
    1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) + 0.028572 * √(2 * L - 7.1106))) +
  8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) +
  4 * √(0.24083 * a1F2 L / 2) * (0.057144 + 0.13418 * √(2 * L))

noncomputable def a1X0 (L : ℝ) : ℝ := (L - 8.09) + (L - 1.0986) * a1G L

theorem sqrt2_le : √(2 : ℝ) ≤ 1.414214 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

theorem sqrtK4_le : √(0.24083 * 0.50001 : ℝ) ≤ 0.347014 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

noncomputable def taylor6 (f : ℝ) : ℝ := 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720

/-- `exp(n + f) ≤ e₊ⁿ (T₆(f) + f⁷/4410)` for `0 ≤ f ≤ 1`. -/

theorem exp_le_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    Real.exp (n + f) ≤ 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) := by
  have h := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  have e : Real.exp (n + f) = Real.exp 1 ^ n * Real.exp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; try ring_nf
  have he := Real.exp_one_lt_d9
  have hn : Real.exp 1 ^ n ≤ 2.7182818286 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he.le n
  have hf : Real.exp f ≤ taylor6 f + f ^ 7 / 4410 := by
    refine h.trans (le_of_eq ?_)
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (Real.exp_pos _).le (by positivity)

/-- `e₋ⁿ T₆(f) ≤ exp(n + f)` for `0 ≤ f`. -/

theorem exp_ge_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) :
    2.7182818283 ^ n * taylor6 f ≤ Real.exp (n + f) := by
  have h := Real.sum_le_exp_of_nonneg h0 7
  have e : Real.exp (n + f) = Real.exp 1 ^ n * Real.exp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; try ring_nf
  have he := Real.exp_one_gt_d9
  have hn : 2.7182818283 ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he.le n
  have hf : taylor6 f ≤ Real.exp f := by
    refine le_trans (le_of_eq ?_) h
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (by unfold taylor6; positivity) (pow_nonneg (Real.exp_pos 1).le n)

/-- Numerical upper bound for a logarithm: `log z ≤ n + f` if `z ≤ e₋ⁿ T₆(f)`. -/

theorem log_le_num {z : ℝ} (n : ℕ) (f : ℝ) (hz : 0 < z) (h0 : 0 ≤ f)
    (h : z ≤ 2.7182818283 ^ n * taylor6 f) : Real.log z ≤ n + f := by
  rw [Real.log_le_iff_le_exp hz]; exact h.trans (exp_ge_aux n h0)

/-- Numerical lower bound for a logarithm: `n + f ≤ log z` if `e₊ⁿ (T₆(f) + f⁷/4410) ≤ z`. -/

theorem le_log_num {z : ℝ} (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (h : 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) ≤ z) : (n : ℝ) + f ≤ Real.log z := by
  have hz : 0 < z := lt_of_lt_of_le (by unfold taylor6; positivity) h
  rw [Real.le_log_iff_exp_le hz]; exact (exp_le_aux n h0 h1).trans h
end TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs
noncomputable def a1E (L : ℝ) : ℝ :=
  4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * (1 / L + 0.49045 / L ^ 2)) +
    0.007143 * (√2 * (1 - 6.0119 / L)) + 1.73207 * (1 / L + 1.0373 / L ^ 2) +
    0.028572 * √2 / L)) +
  8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) / (L * √L) +
  4 * √(0.24083 * a1F2 L / 2) * (0.057144 / (L * √L) + 0.13418 * √2 / L)

theorem sqrt6_le : √6 ≤ 2.44949 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem sqrt103_le : √1.03 ≤ 1.01489 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem a1E_piece {L a b sa u3 w e : ℝ} (ha : 15.6 ≤ a) (haL : a ≤ L) (hLb : L ≤ b)
    (hsa : sa ^ 2 ≤ a) (hsa0 : 0 < sa) (h3 : Real.log (2 * b) ≤ u3) (hw0 : 0 ≤ w)
    (hw : 0.24083 * (1.7882 * u3 + 0.9549) / 2 ≤ w ^ 2)
    (he : 4 * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * (1 / a + 0.49045 / a ^ 2)) +
      0.007143 * (1.414214 * (1 - 6.0119 / b)) + 1.73207 * (1 / a + 1.0373 / a ^ 2) +
      0.028572 * 1.414214 / a)) +
      8 * 1.4262 * 1.73207 * 0.347014 / (a * sa) +
      4 * w * (0.057144 / (a * sa) + 0.13418 * 1.414214 / a) ≤ e) :
    a1E L ≤ e := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  refine le_trans ?_ he
  unfold a1E
  have h1 : 1 / L ≤ 1 / a := one_div_le_one_div_of_le ha0 haL
  have h2 : 0.49045 / L ^ 2 ≤ 0.49045 / a ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ha0.le haL 2)
  have h2' : 1.0373 / L ^ 2 ≤ 1.0373 / a ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ha0.le haL 2)
  have h3' : 1 - 6.0119 / L ≤ 1 - 6.0119 / b := by
    have : 6.0119 / b ≤ 6.0119 / L := div_le_div_of_nonneg_left (by norm_num) hL0 hLb
    linarith
  have h3'' : 0 ≤ 1 - 6.0119 / L := by rw [sub_nonneg, div_le_one hL0]; linarith
  have hsa' : sa ≤ √a := Real.le_sqrt_of_sq_le hsa
  have hsL : sa ≤ √L := hsa'.trans (Real.sqrt_le_sqrt haL)
  have h4 : a * sa ≤ L * √L := mul_le_mul haL hsL hsa0.le hL0.le
  have h5 : ∀ c : ℝ, 0 ≤ c → c / (L * √L) ≤ c / (a * sa) := fun c hc =>
    div_le_div_of_nonneg_left hc (by positivity) h4
  have h6 : a1F2 L ≤ 1.7882 * u3 + 0.9549 := by
    unfold a1F2
    have := Real.log_le_log (by positivity) (show 2 * L ≤ 2 * b by linarith)
    linarith
  have hF2 : 0 ≤ a1F2 L := by
    unfold a1F2; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * L by linarith); positivity
  have hsw : √(0.24083 * a1F2 L / 2) ≤ w := by
    rw [Real.sqrt_le_left hw0]; nlinarith
  have s6 := sqrt6_le
  have s103 := sqrt103_le
  have s2 := sqrt2_le
  have sK := sqrtK4_le
  have h7 : 0.028572 * √2 / L ≤ 0.028572 * 1.414214 / a :=
    div_le_div_of_nonneg_left (by positivity) ha0 haL |>.trans' (by gcongr)
  have h8 : 0.13418 * √2 / L ≤ 0.13418 * 1.414214 / a :=
    div_le_div_of_nonneg_left (by positivity) ha0 haL |>.trans' (by gcongr)
  have h9 := h5 0.057144 (by norm_num)
  have h10 : 8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) / (L * √L) ≤
      8 * 1.4262 * 1.73207 * 0.347014 / (a * sa) :=
    (h5 _ (by positivity)).trans (by gcongr)
  gcongr

/-! ### `L ≥ 70` -/

theorem log70_le : Real.log 70 ≤ 4.2486 := by
  have := log_le_num (z := 70) 4 0.2486 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem a1SEC_le {L : ℝ} (hL : 15.6 ≤ L) : a1SEC L ≤ a1E L * (L * √L) := by
  have hL0 : 0 < L := by linarith
  have hs : 0 < √L := Real.sqrt_pos.2 hL0
  have hss : √L * √L = L := Real.mul_self_sqrt hL0.le
  have hs2 : √(2 * L) = √2 * √L := Real.sqrt_mul (by norm_num) L
  -- (a)
  have ha : √(L + 0.9809) ≤ √L + 0.49045 / √L := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (√L + 0.49045 / √L) ^ 2 = L + 0.9809 + 0.49045 ^ 2 / L := by
      field_simp; rw [show √L ^ 2 = L by rw [sq, hss]]; ring
    rw [this]; have : 0 ≤ 0.49045 ^ 2 / L := by positivity
    linarith
  -- (b), (d)
  have hb : √(2 * L - 7.1106) ≤ √2 * √L := by
    rw [← hs2]; exact Real.sqrt_le_sqrt (by linarith)
  -- (c)
  have hc : √(L - 1.0986) + 1 / √(L - 1.0986) ≤ √L + 1.0373 / √L := by
    have h1 : √(L - 1.0986) ≤ √L := Real.sqrt_le_sqrt (by linarith)
    have h2 : 1 / √(L - 1.0986) ≤ 1.0373 / √L := by
      have hp : 0 < √(L - 1.0986) := Real.sqrt_pos.2 (by linarith)
      rw [div_le_div_iff₀ hp hs, one_mul]
      have : √L ≤ 1.0373 * √(L - 1.0986) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith
      linarith
    linarith
  have hk : 0 ≤ (0.49075 : ℝ) := by norm_num
  unfold a1SEC a1E
  have e1 : (√6 / 4 * (√1.03 * 2.0795 * (1 / L + 0.49045 / L ^ 2))) * (L * √L) =
      √6 / 4 * (√1.03 * 2.0795 * (√L + 0.49045 / √L)) := by
    field_simp; rw [show √L ^ 2 = L by rw [sq, hss]]; ring
  have e2 : 0.007143 * (√2 * (1 - 6.0119 / L)) * (L * √L) =
      0.007143 * (√2 * √L * (L - 6.0119)) := by field_simp
  have e3 : 1.73207 * (1 / L + 1.0373 / L ^ 2) * (L * √L) = 1.73207 * (√L + 1.0373 / √L) := by
    field_simp; rw [show √L ^ 2 = L by rw [sq, hss]]; ring
  have e4 : 0.028572 * √2 / L * (L * √L) = 0.028572 * (√2 * √L) := by field_simp
  have e5 : 8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) / (L * √L) * (L * √L) =
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) := by field_simp
  have e6 : 4 * √(0.24083 * a1F2 L / 2) * (0.057144 / (L * √L) + 0.13418 * √2 / L) * (L * √L) =
      4 * √(0.24083 * a1F2 L / 2) * (0.057144 + 0.13418 * √(2 * L)) := by
    rw [hs2]; field_simp
  have hA1 : √6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) ≤
      √6 / 4 * (√1.03 * 2.0795 * (√L + 0.49045 / √L)) := by gcongr
  have hA2 : 0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) ≤ 0.007143 * (√2 * √L * (L - 6.0119)) := by
    gcongr; linarith
  have hA3 : 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) ≤ 1.73207 * (√L + 1.0373 / √L) := by
    gcongr
  have hA4 : 0.028572 * √(2 * L - 7.1106) ≤ 0.028572 * (√2 * √L) := by gcongr
  have expand : (4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * (1 / L + 0.49045 / L ^ 2)) +
      0.007143 * (√2 * (1 - 6.0119 / L)) + 1.73207 * (1 / L + 1.0373 / L ^ 2) +
      0.028572 * √2 / L)) +
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) / (L * √L) +
      4 * √(0.24083 * a1F2 L / 2) * (0.057144 / (L * √L) + 0.13418 * √2 / L)) * (L * √L) =
      4 * (0.49075 * ((√6 / 4 * (√1.03 * 2.0795 * (1 / L + 0.49045 / L ^ 2))) * (L * √L) +
        0.007143 * (√2 * (1 - 6.0119 / L)) * (L * √L) +
        1.73207 * (1 / L + 1.0373 / L ^ 2) * (L * √L) + 0.028572 * √2 / L * (L * √L))) +
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) / (L * √L) * (L * √L) +
      4 * √(0.24083 * a1F2 L / 2) * (0.057144 / (L * √L) + 0.13418 * √2 / L) * (L * √L) := by ring
  rw [expand, e1, e2, e3, e4, e5, e6]
  nlinarith

/-! ### One piece -/

/-- `(L - c)/L² ≤ (a - c)/a²` for `2c ≤ a ≤ L`. -/

theorem log140_le : Real.log 140 ≤ 4.9418 := by
  have := log_le_num (z := 140) 4 0.9418 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem a1E_asym {L : ℝ} (hL : 70 ≤ L) : a1E L ≤ 0.1309 := by
  have hL0 : 0 < L := by linarith
  have hsL : 8.3666 ≤ √L := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hlog : Real.log (2 * L) ≤ 4.9418 + (L - 70) / 70 := by
    have h1 : Real.log (2 * L) = Real.log 140 + Real.log (L / 70) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp; ring
    have h2 := Real.log_le_sub_one_of_pos (show 0 < L / 70 by positivity)
    have : L / 70 - 1 = (L - 70) / 70 := by field_simp
    linarith [log140_le]
  have hF20 : 0 ≤ a1F2 L := by
    unfold a1F2; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * L by linarith); positivity
  have hW : √(0.24083 * a1F2 L / 2) ≤ 1.0859 * (L / 70) := by
    rw [Real.sqrt_le_left (by positivity)]
    unfold a1F2
    have hv : 1 ≤ L / 70 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have e : (L - 70) / 70 = L / 70 - 1 := by field_simp
    rw [e] at hlog
    nlinarith
  have s6 := sqrt6_le
  have s103 := sqrt103_le
  have s2 := sqrt2_le
  have sK := sqrtK4_le
  have h1 : 1 / L ≤ 1 / 70 := one_div_le_one_div_of_le (by norm_num) hL
  have h2 : 1 / L ^ 2 ≤ 1 / 4900 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h3 : 1 - 6.0119 / L ≤ 1 := by
    have : 0 ≤ 6.0119 / L := by positivity
    linarith
  have h3' : 0 ≤ 1 - 6.0119 / L := by rw [sub_nonneg, div_le_one hL0]; linarith
  have h4 : 1 / (L * √L) ≤ 1 / (70 * 8.3666) :=
    one_div_le_one_div_of_le (by norm_num) (mul_le_mul hL hsL (by norm_num) hL0.le)
  have hA : √6 / 4 * (√1.03 * 2.0795 * (1 / L + 0.49045 / L ^ 2)) ≤
      2.44949 / 4 * (1.01489 * 2.0795 * (1 / 70 + 0.49045 / 4900)) := by
    have : 0.49045 / L ^ 2 ≤ 0.49045 / 4900 := by
      rw [div_eq_mul_one_div 0.49045 (L ^ 2), div_eq_mul_one_div 0.49045 4900]; gcongr
    gcongr
  have hB : 1.73207 * (1 / L + 1.0373 / L ^ 2) ≤ 1.73207 * (1 / 70 + 1.0373 / 4900) := by
    have : 1.0373 / L ^ 2 ≤ 1.0373 / 4900 := by
      rw [div_eq_mul_one_div 1.0373 (L ^ 2), div_eq_mul_one_div 1.0373 4900]; gcongr
    gcongr
  have hC : 0.007143 * (√2 * (1 - 6.0119 / L)) ≤ 0.007143 * 1.414214 := by
    have : √2 * (1 - 6.0119 / L) ≤ 1.414214 * 1 := mul_le_mul s2 h3 h3' (by norm_num)
    linarith
  have hD : 0.028572 * √2 / L ≤ 0.028572 * 1.414214 / 70 := by
    rw [div_eq_mul_one_div (0.028572 * √2) L, div_eq_mul_one_div (0.028572 * 1.414214) 70]
    gcongr
  have hE : 8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) / (L * √L) ≤
      8 * 1.4262 * 1.73207 * 0.347014 / (70 * 8.3666) := by
    rw [div_eq_mul_one_div _ (L * √L), div_eq_mul_one_div _ (70 * 8.3666)]; gcongr
  have hF : 4 * √(0.24083 * a1F2 L / 2) * (0.057144 / (L * √L) + 0.13418 * √2 / L) ≤
      4 * 1.0859 * (0.057144 / (70 * 8.3666) * 70 + 0.13418 * 1.414214) / 70 := by
    have e : 4 * √(0.24083 * a1F2 L / 2) * (0.057144 / (L * √L) + 0.13418 * √2 / L) =
        4 * (√(0.24083 * a1F2 L / 2) / L) * (0.057144 / √L + 0.13418 * √2) := by
      field_simp
    rw [e]
    have hW' : √(0.24083 * a1F2 L / 2) / L ≤ 1.0859 / 70 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
    have hq : 0.057144 / √L ≤ 0.057144 / 8.3666 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsL
    have : 4 * (√(0.24083 * a1F2 L / 2) / L) * (0.057144 / √L + 0.13418 * √2) ≤
        4 * (1.0859 / 70) * (0.057144 / 8.3666 + 0.13418 * 1.414214) := by
      gcongr
    refine this.trans (le_of_eq ?_); ring
  unfold a1E
  have : (4 : ℝ) * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * (1 / 70 + 0.49045 / 4900)) +
      0.007143 * 1.414214 + 1.73207 * (1 / 70 + 1.0373 / 4900) +
      0.028572 * 1.414214 / 70)) +
      8 * 1.4262 * 1.73207 * 0.347014 / (70 * 8.3666) +
      4 * 1.0859 * (0.057144 / (70 * 8.3666) * 70 + 0.13418 * 1.414214) / 70 ≤ 0.1309 := by
    norm_num
  nlinarith

theorem a1M1_asym {L : ℝ} (hL : 70 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) ≤ 1.0002 * (L * √L) := by
  have hL0 : 0 < L := by linarith
  set s := Real.log L
  have hs0 : Real.log 70 ≤ s := Real.log_le_log (by norm_num) hL
  set d := s - Real.log 70
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hs : s ≤ 4.2486 + d := by simp only [d]; linarith [log70_le]
  have hLd : 70 * (1 + d + d ^ 2 / 2) ≤ L := by
    have h1 := Real.quadratic_le_exp_of_nonneg hd
    have h2 : Real.exp d * 70 = L := by
      simp only [d, s]; rw [Real.exp_sub, Real.exp_log hL0, Real.exp_log (by norm_num)]; field_simp
    nlinarith
  have hG0 : 0 ≤ a1G L := by
    unfold a1G
    have : 1 ≤ Real.log (L - 6.0119) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    linarith
  have hF : a1F0 L ≤ 1.7882 * s + 0.9549 := by
    unfold a1F0; have := Real.log_le_log (by linarith) (show L - 1.7917 ≤ L by linarith); linarith
  have hF0 : 0 ≤ a1F0 L := by
    unfold a1F0; have := Real.log_nonneg (show (1 : ℝ) ≤ L - 1.7917 by linarith); positivity
  have hX : a1X0 L ≤ L * (s + 0.268) := by
    unfold a1X0
    have h1 : a1G L ≤ s - 0.732 := by
      unfold a1G; have := Real.log_le_log (by linarith) (show L - 6.0119 ≤ L by linarith); linarith
    nlinarith
  have hX0 : 0 ≤ a1X0 L := by
    unfold a1X0; nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - 1.0986 by linarith) hG0]
  have hB : a1B0 L ≤ 0.15107 * L := by unfold a1B0; linarith
  have hB0 : 0 ≤ a1B0 L := by unfold a1B0; nlinarith
  have hs1 : 0 ≤ s := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 70 by norm_num)]
  have hpoly : 12 * (1.7882 * s + 0.9549) * (s + 0.268) * 0.15107 ≤ 1.0002 ^ 2 * L := by
    have : 12 * (1.7882 * s + 0.9549) * (s + 0.268) * 0.15107 ≤
        12 * (1.7882 * (4.2486 + d) + 0.9549) * (4.2486 + d + 0.268) * 0.15107 := by
      gcongr
    nlinarith [mul_nonneg hd hd]
  have hprod : 12 * a1F0 L * a1X0 L * a1B0 L ≤ 1.0002 ^ 2 * L ^ 3 := by
    calc 12 * a1F0 L * a1X0 L * a1B0 L ≤ 12 * (1.7882 * s + 0.9549) * (L * (s + 0.268)) *
          (0.15107 * L) := by
          apply mul_le_mul _ hB hB0
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg hL0.le (by linarith)))
          exact mul_le_mul (by linarith) hX hX0 (mul_nonneg (by norm_num) (by linarith))
      _ = 12 * (1.7882 * s + 0.9549) * (s + 0.268) * 0.15107 * L ^ 2 := by ring
      _ ≤ 1.0002 ^ 2 * L * L ^ 2 := by gcongr
      _ = _ := by ring
  have hss : √L * √L = L := Real.mul_self_sqrt hL0.le
  rw [Real.sqrt_le_left (by positivity)]
  calc 12 * a1F0 L * a1X0 L * a1B0 L ≤ 1.0002 ^ 2 * L ^ 3 := hprod
    _ = (1.0002 * (L * √L)) ^ 2 := by rw [mul_pow, mul_pow, sq (√L), hss]; ring

theorem a1M1_piece {L a b u1 u2 Bb m : ℝ} (ha : 15.6 ≤ a) (haL : a ≤ L) (hLb : L ≤ b)
    (h1 : Real.log (b - 1.7917) ≤ u1) (h2 : Real.log (b - 6.0119) ≤ u2)
    (hB : 0.15107 * ((L - 7.7583) / L ^ 2) ≤ Bb) (hm0 : 0 ≤ m)
    (hm : 12 * (1.7882 * u1 + 0.9549) * (1 - 8.09 / b + (1 - 1.0986 / b) * (u2 - 0.732)) * Bb ≤
      m ^ 2) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) ≤ m * (L * √L) := by
  have hL0 : 0 < L := by linarith
  have hb0 : 0 < b := by linarith
  -- `F₀ ≤ 1.7882 u1 + 0.9549`.
  have hF : a1F0 L ≤ 1.7882 * u1 + 0.9549 := by
    unfold a1F0
    have := Real.log_le_log (by linarith) (show L - 1.7917 ≤ b - 1.7917 by linarith)
    linarith
  have hF0 : 0 ≤ a1F0 L := by
    unfold a1F0; have := Real.log_nonneg (show (1 : ℝ) ≤ L - 1.7917 by linarith); positivity
  -- `G ≥ 0` and `X₀/L ≤ …`.
  have hG0 : 0 ≤ a1G L := by
    unfold a1G
    have : 1 ≤ Real.log (L - 6.0119) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    linarith
  have hGb : a1G L ≤ u2 - 0.732 := by
    unfold a1G
    have := Real.log_le_log (by linarith) (show L - 6.0119 ≤ b - 6.0119 by linarith)
    linarith
  have hX : a1X0 L ≤ L * (1 - 8.09 / b + (1 - 1.0986 / b) * (u2 - 0.732)) := by
    unfold a1X0
    have h1 : 1 - 8.09 / L ≤ 1 - 8.09 / b := by
      have : 8.09 / b ≤ 8.09 / L := div_le_div_of_nonneg_left (by norm_num) hL0 hLb
      linarith
    have h2 : 1 - 1.0986 / L ≤ 1 - 1.0986 / b := by
      have : 1.0986 / b ≤ 1.0986 / L := div_le_div_of_nonneg_left (by norm_num) hL0 hLb
      linarith
    have h3 : 0 ≤ 1 - 1.0986 / L := by
      rw [sub_nonneg, div_le_one hL0]; linarith
    have h4 : (1 - 1.0986 / L) * a1G L ≤ (1 - 1.0986 / b) * (u2 - 0.732) :=
      mul_le_mul h2 hGb hG0 (by linarith)
    have e : L - 8.09 + (L - 1.0986) * a1G L = L * ((1 - 8.09 / L) + (1 - 1.0986 / L) * a1G L) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
  have hX0 : 0 ≤ a1X0 L := by
    unfold a1X0; nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - 1.0986 by linarith) hG0]
  -- `B₀ ≤ 0.15107 (L - 7.7583)`: `B₀/L² ≤ Bb`.
  have hB0 : a1B0 L ≤ Bb * L ^ 2 := by
    unfold a1B0
    have : 0.15107 * (L - 7.7583) = Bb * L ^ 2 - (Bb * L ^ 2 - 0.15107 * (L - 7.7583)) := by ring
    have h' : 0.15107 * (L - 7.7583) ≤ Bb * L ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hB; linarith
    nlinarith
  have hB00 : 0 ≤ a1B0 L := by unfold a1B0; nlinarith
  have hXX : 0 ≤ 1 - 8.09 / b + (1 - 1.0986 / b) * (u2 - 0.732) := by
    have := mul_nonneg hL0.le hX0
    by_contra hneg; push Not at hneg
    have : L * (1 - 8.09 / b + (1 - 1.0986 / b) * (u2 - 0.732)) < 0 :=
      mul_neg_of_pos_of_neg hL0 hneg
    linarith
  have hprod : 12 * a1F0 L * a1X0 L * a1B0 L ≤ m ^ 2 * L ^ 3 := by
    have hBb : 0 ≤ Bb := le_trans (by positivity) (show 0 ≤ a1B0 L / L ^ 2 by positivity) |>.trans
      (by rw [div_le_iff₀ (by positivity)]; exact hB0)
    have hu1 : 0 ≤ 1.7882 * u1 + 0.9549 := hF0.trans hF
    calc 12 * a1F0 L * a1X0 L * a1B0 L
        ≤ 12 * (1.7882 * u1 + 0.9549) * (L * (1 - 8.09 / b + (1 - 1.0986 / b) * (u2 - 0.732))) *
            (Bb * L ^ 2) := by
          apply mul_le_mul _ hB0 hB00 (by positivity)
          exact mul_le_mul (by linarith) hX hX0 (by positivity)
      _ = 12 * (1.7882 * u1 + 0.9549) * (1 - 8.09 / b + (1 - 1.0986 / b) * (u2 - 0.732)) * Bb *
            L ^ 3 := by ring
      _ ≤ m ^ 2 * L ^ 3 := by gcongr
  have hss : √L * √L = L := Real.mul_self_sqrt hL0.le
  rw [Real.sqrt_le_left (by positivity)]
  calc 12 * a1F0 L * a1X0 L * a1B0 L ≤ m ^ 2 * L ^ 3 := hprod
    _ = (m * (L * √L)) ^ 2 := by rw [mul_pow, mul_pow, sq (√L), hss]; ring

theorem div_sq_le_max {L c : ℝ} (hc : 0 < c) (hL : 0 < L) : (L - c) / L ^ 2 ≤ 1 / (4 * c) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (L - 2 * c)]

/-- The main term on a piece `[a, b]`. -/

theorem a1_piece_0 {L : ℝ} (haL : (15.6 : ℝ) ≤ L) (hLb : L ≤ 16.4) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 15.6) (b := 16.4) (u1 := 2 + 0.6816) (u2 := 2 + 0.3407)
    (Bb := 0.0048681) (m := 0.82121) (by norm_num) haL hLb
    (log_le_num 2 0.6816 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.3407 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_le_max (c := 7.7583) (by norm_num) (by linarith))
        (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 15.6) (b := 16.4) (sa := 3.94968) (u3 := 3 + 0.4905)
    (w := 0.93091) (e := 0.57788) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.4905 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem div_sq_anti {a L c : ℝ} (_hc : 0 ≤ c) (ha0 : 0 < a) (ha : 2 * c ≤ a) (haL : a ≤ L) :
    (L - c) / L ^ 2 ≤ (a - c) / a ^ 2 := by
  have hL0 : 0 < L := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 haL) (show 0 ≤ a * L - c * (L + a) by nlinarith)]

/-- `(L - c)/L² ≤ 1/(4c)`. -/

theorem a1_piece_1 {L : ℝ} (haL : (16.4 : ℝ) ≤ L) (hLb : L ≤ 17.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 16.4) (b := 17.3) (u1 := 2 + 0.7414) (u2 := 2 + 0.4238)
    (Bb := 0.0048539) (m := 0.84979) (by norm_num) haL hLb
    (log_le_num 2 0.7414 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.4238 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 16.4) (b := 17.3) (sa := 4.04969) (u3 := 3 + 0.5439)
    (w := 0.93706) (e := 0.54738) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.5439 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_10 {L : ℝ} (haL : (41 : ℝ) ≤ L) (hLb : L ≤ 52) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 41) (b := 52) (u1 := 3 + 0.9163) (u2 := 3 + 0.8285)
    (Bb := 0.0029875) (m := 1.05151) (by norm_num) haL hLb
    (log_le_num 3 0.9163 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 3 0.8285 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 41) (b := 52) (sa := 6.40312) (u3 := 4 + 0.6444)
    (w := 1.05596) (e := 0.21371) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 4 0.6444 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_11 {L : ℝ} (haL : (52 : ℝ) ≤ L) (hLb : L ≤ 70) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 52) (b := 70) (u1 := 4 + 0.2226) (u2 := 4 + 0.1587)
    (Bb := 0.0024718) (m := 1.0364) (by norm_num) haL hLb
    (log_le_num 4 0.2226 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 4 0.1587 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 52) (b := 70) (sa := 7.2111) (u3 := 4 + 0.9417)
    (w := 1.08585) (e := 0.1704) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 4 0.9417 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_2 {L : ℝ} (haL : (17.3 : ℝ) ≤ L) (hLb : L ≤ 18.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 17.3) (b := 18.3) (u1 := 2 + 0.8039) (u2 := 2 + 0.5087)
    (Bb := 0.0048163) (m := 0.8767) (by norm_num) haL hLb
    (log_le_num 2 0.8039 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.5087 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 17.3) (b := 18.3) (sa := 4.15932) (u3 := 3 + 0.6001)
    (w := 0.9435) (e := 0.51672) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.6001 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_3 {L : ℝ} (haL : (18.3 : ℝ) ≤ L) (hLb : L ≤ 19.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 18.3) (b := 19.5) (u1 := 2 + 0.8741) (u2 := 2 + 0.6019)
    (Bb := 0.0047554) (m := 0.90397) (by norm_num) haL hLb
    (log_le_num 2 0.8741 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.6019 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 18.3) (b := 19.5) (sa := 4.27784) (u3 := 3 + 0.6636)
    (w := 0.95072) (e := 0.48654) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.6636 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_4 {L : ℝ} (haL : (19.5 : ℝ) ≤ L) (hLb : L ≤ 21) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 19.5) (b := 21) (u1 := 2 + 0.9555) (u2 := 2 + 0.7073)
    (Bb := 0.0046649) (m := 0.932) (by norm_num) haL hLb
    (log_le_num 2 0.9555 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.7073 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 19.5) (b := 21) (sa := 4.41588) (u3 := 3 + 0.7377)
    (w := 0.95907) (e := 0.45475) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.7377 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_5 {L : ℝ} (haL : (21 : ℝ) ≤ L) (hLb : L ≤ 23) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 21) (b := 23) (u1 := 3 + 0.0544) (u2 := 2 + 0.8326)
    (Bb := 0.0045362) (m := 0.96183) (by norm_num) haL hLb
    (log_le_num 3 0.0544 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.8326 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 21) (b := 23) (sa := 4.58257) (u3 := 3 + 0.8287)
    (w := 0.96923) (e := 0.42056) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.8287 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_6 {L : ℝ} (haL : (23 : ℝ) ≤ L) (hLb : L ≤ 25.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 23) (b := 25.5) (u1 := 3 + 0.1659) (u2 := 2 + 0.9699)
    (Bb := 0.0043527) (m := 0.98793) (by norm_num) haL hLb
    (log_le_num 3 0.1659 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 2 0.9699 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 23) (b := 25.5) (sa := 4.79583) (u3 := 3 + 0.9319)
    (w := 0.98063) (e := 0.38232) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 3 0.9319 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_7 {L : ℝ} (haL : (25.5 : ℝ) ≤ L) (hLb : L ≤ 29) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 25.5) (b := 29) (u1 := 3 + 0.3036) (u2 := 3 + 0.135)
    (Bb := 0.0041219) (m := 1.01465) (by norm_num) haL hLb
    (log_le_num 3 0.3036 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 3 0.135 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 25.5) (b := 29) (sa := 5.04975) (u3 := 4 + 0.0605)
    (w := 0.99465) (e := 0.34362) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 4 0.0605 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_8 {L : ℝ} (haL : (29 : ℝ) ≤ L) (hLb : L ≤ 34) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 29) (b := 34) (u1 := 3 + 0.4723) (u2 := 3 + 0.3318)
    (Bb := 0.0038157) (m := 1.03694) (by norm_num) haL hLb
    (log_le_num 3 0.4723 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 3 0.3318 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 29) (b := 34) (sa := 5.38516) (u3 := 4 + 0.2196)
    (w := 1.01172) (e := 0.30133) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 4 0.2196 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_9 {L : ℝ} (haL : (34 : ℝ) ≤ L) (hLb : L ≤ 41) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_piece (a := 34) (b := 41) (u1 := 3 + 0.6689) (u2 := 3 + 0.5551)
    (Bb := 0.0034294) (m := 1.04787) (by norm_num) haL hLb
    (log_le_num 3 0.6689 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (log_le_num 3 0.5551 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    ((mul_le_mul_of_nonneg_left (div_sq_anti (c := 7.7583) (by norm_num) (by norm_num)
        (by norm_num) haL) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have he := a1E_piece (a := 34) (b := 41) (sa := 5.83095) (u3 := 4 + 0.4068)
    (w := 1.03145) (e := 0.25681) (by norm_num) haL hLb (by norm_num) (by norm_num)
    (log_le_num 4 0.4068 (by norm_num) (by norm_num) (by norm_num [taylor6]))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]

theorem a1_piece_asym {L : ℝ} (hL : 70 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := a1M1_asym hL
  have he := a1E_asym hL
  have hs := a1SEC_le (show (15.6 : ℝ) ≤ L by linarith)
  have hLL : 0 ≤ L * √L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hLL]
end TernaryGoldbach.MinorArcs


