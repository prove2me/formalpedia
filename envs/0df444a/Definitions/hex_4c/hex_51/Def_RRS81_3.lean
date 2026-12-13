-- Prove2me | Definitions.hex_4c.hex_51.Def_RRS81_3
-- name    : RRS81_3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T03:14:45.502262+00:00
-- url     : https://prove2.me/theorems/4c51294b-c1a7-5ce3-959e-43ea52b14f7f
-- title:
--   RSBounds mobius003 port RRS81_3
-- statement:
--   Mechanical port of 2 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/TernaryGoldbach/Explicit/ZeroCount.lean; https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/TernaryGoldbach/Explicit/LogDerivL.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_26.hex_1e.Def_RSCOMPAT3
import Definitions.hex_ec.hex_c6.Def_RRS81_0
import Definitions.hex_90.hex_c7.Def_RRS81_1
import Definitions.hex_e1.hex_ad.Def_S81_0
import Definitions.hex_39.hex_81.Def_S81_1
import Definitions.hex_62.hex_e1.Def_S81_2
import Definitions.hex_e1.hex_ad.Def_S81_0
import Definitions.hex_39.hex_81.Def_S81_1
import Definitions.hex_62.hex_e1.Def_S81_2
-- ==== TernaryGoldbach.Explicit.ZeroCount ====

/-!
# A crude count of the zeros of `L(s, χ)` (`χ ≠ 1`)

By Jensen's formula (`AnalyticOnNhd.sum_divisor_le`) on the discs `|s − (2 + iT)| ≤ 1.6 < 1.95`,
which stay in `ℜs ≥ 0.05` where `|L(s, χ)| ≤ (q + 1)|s|/ℜs`, and `|L(2 + iT, χ)| ≥ 2 − ζ(2)`:
the zeros (with multiplicity) in `|s − (2 + iT)| ≤ 1.6` — in particular those with `ℜs ≥ 1/2`,
`|ℑs − T| ≤ 1/2` — number at most `(log(q + 1) + log(|T| + 4) + 4.04)/0.1978`.
-/

open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

/-- `|L(s, χ) − 1| ≤ ζ(2) − 1` on `ℜs = 2`, so `|L(s, χ)| ≥ 2 − π²/6`. -/
theorem norm_LFunction_two_ge (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    2 - π ^ 2 / 6 ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries]
  have hsum := χ.LSeriesSummable_of_one_lt_re hs1
  rw [hsum.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n => χ (n : ZMod q)) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  set c : ℕ → ℝ := fun n => if n = 1 then 0 else 1 / (n : ℝ) ^ 2
  have hc : HasSum c (π ^ 2 / 6 - 1) := by
    have h := hasSum_zeta_two
    have h' := h.summable.tsum_eq_add_tsum_ite 1
    rw [h.tsum_eq] at h'
    have : ∑' n, c n = π ^ 2 / 6 - 1 := by simp only [c]; norm_num at h' ⊢; linarith
    rw [← this]
    exact (h.summable.congr_cofinite (by
      filter_upwards [Filter.eventually_cofinite_ne 1] with n hn
      simp [c, hn])).hasSum
  have hb : ‖∑' n, (if n = 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) s n)‖ ≤
      π ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded hc fun n => ?_
    by_cases hn : n = 1
    · simp [c, hn]
    · simp only [c, hn, ite_false]
      rw [LSeries.norm_term_eq]
      split_ifs with h0
      · simp [h0]
      · rw [hs]
        have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
        have : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        rw [Real.rpow_two]
        exact div_le_div_of_nonneg_right this (by positivity)
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n, (if n = 1 then 0 else
    LSeries.term (fun n => χ (n : ZMod q)) s n)))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

/-- **Crude zero count** (Jensen): the zeros of `L(s, χ)` with `|s − (2 + iT)| ≤ 1.6`, counted with
multiplicity, number at most `(log(q + 1) + log(|T| + 4) + 4.04) / 0.1978`. -/
theorem zero_count_disc {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall (2 + T * I) |(1.6 : ℝ)|) u : ℤ) : ℝ) ≤
      (Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + 4.04) / 0.1978 := by
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcn : ‖c‖ ≤ 2 + |T| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real, Real.norm_eq_abs]
  set M : ℝ := ((q : ℝ) + 1) * (|T| + 4) / 0.05 with hM
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ (by norm_num)]
    have : (1:ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    nlinarith [abs_nonneg T]
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall c |(1.95 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hLc := norm_LFunction_two_ge χ hcre
  have hpi := Real.pi_lt_d4
  have hLc0 : (0.355 : ℝ) ≤ ‖χ.LFunction c‖ := by nlinarith [Real.pi_pos]
  have hfc : χ.LFunction c ≠ 0 := by
    intro h; rw [h, norm_zero] at hLc0; norm_num at hLc0
  have hbound : ∀ z ∈ sphere c |(1.95 : ℝ)|, ‖χ.LFunction z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ) < 1.95)] at hz
    have hre : 0.05 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [Complex.sub_re, hcre, hz] at this
      linarith [neg_abs_le (z.re - 2)]
    have hzn : ‖z‖ ≤ |T| + 4 := by
      have := norm_le_insert' z c
      have h2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
          _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      linarith
    refine (norm_LFunction_le hχ (by linarith)).trans ?_
    rw [hM]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hzn (by positivity))
      (by norm_num) hre
  have h := hf.sum_divisor_le (r := 1.6) (R := 1.95) (by norm_num) (by norm_num) hM1 hfc hbound
  refine h.trans ?_
  have hlogR : (0.1978 : ℝ) ≤ Real.log (1.95 / 1.6) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound' (x := 0.1978) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have hnum : Real.log (M / ‖χ.LFunction c‖) ≤
      Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + 4.04 := by
    have hq1 : (0:ℝ) < (q : ℝ) + 1 := by positivity
    have hT4 : (0:ℝ) < |T| + 4 := by positivity
    have h1 : M / ‖χ.LFunction c‖ ≤ ((q : ℝ) + 1) * (|T| + 4) * 56.4 := by
      rw [div_le_iff₀ (by linarith), hM]
      have hp : (0:ℝ) < ((q : ℝ) + 1) * (|T| + 4) := by positivity
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have h2 : Real.log (((q : ℝ) + 1) * (|T| + 4) * 56.4) =
        Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + Real.log 56.4 := by
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log 56.4 ≤ 4.04 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      calc (56.4 : ℝ) ≤ 2.7182818283 ^ 4 * 1.04 := by norm_num
        _ ≤ Real.exp 1 ^ 4 * Real.exp 0.04 := by
          gcongr
          have := Real.add_one_le_exp (0.04 : ℝ); linarith
        _ = Real.exp 4.04 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hpos : 0 < M / ‖χ.LFunction c‖ := by
      have : 0 < M := by linarith
      positivity
    calc Real.log (M / ‖χ.LFunction c‖) ≤ Real.log (((q : ℝ) + 1) * (|T| + 4) * 56.4) :=
          Real.log_le_log hpos h1
      _ ≤ _ := by rw [h2]; linarith
  have hnum0 : 0 ≤ Real.log (M / ‖χ.LFunction c‖) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have : ‖χ.LFunction c‖ ≤ M := by
      have := hbound
      -- `|L(c)| ≤ ζ(2) < 2 ≤ M`
      have hle : ‖χ.LFunction c‖ ≤ π ^ 2 / 6 := by
        rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hcre]; norm_num), LSeries]
        refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
        rw [LSeries.norm_term_eq]
        split_ifs with h0
        · simp [h0]
        · rw [hcre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      have h20 : (20 : ℝ) ≤ M := by
        rw [hM, le_div_iff₀ (by norm_num)]
        have : (1:ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
        nlinarith [abs_nonneg T]
      have hp2 : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
      linarith
    linarith
  calc Real.log (M / ‖χ.LFunction c‖) / Real.log (1.95 / 1.6)
      ≤ Real.log (M / ‖χ.LFunction c‖) / 0.1978 := div_le_div_of_nonneg_left hnum0 (by norm_num) hlogR
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by norm_num)

end TernaryGoldbach.Explicit

-- ==== TernaryGoldbach.Explicit.LogDerivL ====

/-!
# `L'/L(z, χ)` near height `T`: Landau's lemma for `L(s, χ)`

For `χ` primitive, `χ ≠ 1`, `T ∈ ℝ`, `c = 2 + iT`: `|L| ≤ B_T` on `|z − c| ≤ 10`, with
`B_T = 512 q⁹ (q + 1)(|T| + 22) e^{π(|T|+10)/2}` (`LGrowth` for `ℜz ≥ 1/4`, `LGrowthLeft` for
`ℜz ≤ 1/4`), and `|L(c)| ≥ 0.355`. Hence, for `|z − c| ≤ 5/2` (`ℜz ∈ [−1/2, 9/2]` on the line
`ℑz = T`), `|L'/L(z) − Σ_{|ρ − c| < 5} m_ρ/(z − ρ)| ≤ 4.8 log(B_T/0.355)`, and there are at most
`log(B_T/0.355)/log 2` zeros in `|ρ − c| ≤ 5`.
-/

open Complex Metric Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

/-- `B_T = 512 q⁹ (q + 1)(|T| + 22) e^{π(|T|+10)/2}`. -/
noncomputable def BT (N : ℕ) (T : ℝ) : ℝ :=
  512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * Real.exp (π * (|T| + 10) / 2)

theorem one_le_BT {N : ℕ} [NeZero N] (T : ℝ) : 512 ≤ BT N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  have he : (1:ℝ) ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
  unfold BT
  have : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) := by
    have h1 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by nlinarith
    have h2 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) := by nlinarith [abs_nonneg T]
    nlinarith
  nlinarith

theorem norm_L_le_BT {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖χ.LFunction w‖ ≤ BT N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have he1 : Real.exp (π * |w.im| / 2) ≤ Real.exp (π * (|T| + 10) / 2) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hwim1 Real.pi_pos.le; linarith
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_LFunction_left hχ hχ1 hre1 h).trans ?_
    unfold BT
    have h1 : |w.im| + 9 ≤ |T| + 22 := by linarith
    have hA : 0 ≤ 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) he1 (by positivity) (by positivity)
  · refine (norm_LFunction_le hχ1 (by linarith)).trans ?_
    have hwn : ‖w‖ ≤ |T| + 22 := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_pos (by linarith : (0:ℝ) < w.re)]; linarith
    have h4 : ((N : ℝ) + 1) * ‖w‖ / w.re ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by
      rw [div_le_iff₀ (by linarith)]
      have hp : 0 ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwn (by positivity : (0:ℝ) ≤ (N : ℝ) + 1)
      have h2 := mul_le_mul_of_nonneg_left h hp
      nlinarith
    refine h4.trans ?_
    have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
    have he : (1:ℝ) ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
    unfold BT
    have hp : 0 ≤ ((N : ℝ) + 1) * (|T| + 22) := by positivity
    calc 4 * ((N : ℝ) + 1) * (|T| + 22) = 4 * (((N : ℝ) + 1) * (|T| + 22)) := by ring
      _ ≤ 512 * (N : ℝ) ^ 9 * (((N : ℝ) + 1) * (|T| + 22)) * Real.exp (π * (|T| + 10) / 2) := by
        have : (4:ℝ) ≤ 512 * (N : ℝ) ^ 9 * Real.exp (π * (|T| + 10) / 2) := by nlinarith
        nlinarith
      _ = _ := by ring

theorem norm_LFunction_two_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 2) : ‖χ.LFunction s‖ ≤ π ^ 2 / 6 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hs]; norm_num), LSeries]
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · rw [hs, Real.rpow_two]
    exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)

theorem norm_L_center_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (T : ℝ) :
    0.355 ≤ ‖χ.LFunction (2 + T * I)‖ := by
  have h := norm_LFunction_two_ge χ (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  nlinarith [Real.pi_pos]

/-- **Landau for `L(s, χ)`** at `c = 2 + iT`, `R = 10`. -/
theorem logDeriv_L_near {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {z : ℂ} (hz : z ∈ closedBall (2 + T * I) (10 / 4))
    (hLz : χ.LFunction z ≠ 0) :
    ‖logDeriv χ.LFunction z - ∑ u ∈ zerosIn χ.LFunction (2 + T * I) 10 (10 / 2),
        ((divB χ.LFunction (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      4.8 * Real.log (BT N T / 0.355) := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BT (N := N) T
  have hcB : ‖χ.LFunction (2 + T * I)‖ < BT N T := by
    have := norm_LFunction_two_le χ (s := 2 + T * I) (by simp)
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h := landau (DirichletCharacter.differentiable_LFunction hχ1) hc0 (by norm_num : (0:ℝ) < 10)
    (fun w hw => norm_L_le_BT hχ hχ1 hw) hcB hz hLz
  refine h.trans ?_
  have hpos : 0 < BT N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BT N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  calc 48 * Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) / 10
      = 4.8 * Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) := by ring
    _ ≤ 4.8 * Real.log (BT N T / 0.355) := by gcongr

/-- **Zero count** in `|ρ − (2 + iT)| ≤ 5`: at most `log(B_T/0.355)/log 2`. -/
theorem zero_count_5 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall (2 + T * I) |(5 : ℝ)|) u : ℤ) : ℝ) ≤
      Real.log (BT N T / 0.355) / Real.log 2 := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BT (N := N) T
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  have h := hf.sum_divisor_le (r := 5) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
    (fun w hw => norm_L_le_BT hχ hχ1 (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < BT N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BT N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  rw [show (10:ℝ) / 5 = 2 by norm_num]
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

end TernaryGoldbach.Explicit


