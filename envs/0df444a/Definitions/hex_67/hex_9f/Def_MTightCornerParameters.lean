-- Prove2me | Definitions.hex_67.hex_9f.Def_MTightCornerParameters
-- name    : MTightCornerParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:16:09.126959+00:00
-- url     : https://prove2.me/theorems/679f8093-3165-54f6-9765-2007a7c6cd32
-- title:
--   Matroid prophet module Submission.TightCorner.Parameters
-- statement:
--   Module `Submission.TightCorner.Parameters` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/Parameters.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000

/-! The rational parameters of Chen §1 and the tight-corner record (352d7251).
The incumbent decay rate 253/250 is *not* the rate used for the record. -/

namespace TightCorner

open Finset

def kappa : ℕ := 57
def phases : ℕ := 33554432
def rho : ℚ := 131 / 256
def h : ℚ := 33 / 256
def t : ℚ := 31840 / 2 ^ 18
def tau : ℚ := 1080 / 2 ^ 18
def boost : ℚ := 129600 / 524288
def ghostRate : ℚ := (t - tau) / (1 - tau)
def theta : ℚ := 536871000 / 536870912
def mu : ℚ := 83 / 8
def nu : ℚ := 84 / 8
def u : ℚ := 53228 / 10000000
def w : ℚ := 19368 / 10000000
def v : ℚ := 809 / 100000
def d : ℚ := 101060 / 100000

def K : ℚ := kappa + nu
def B : ℚ := theta ^ phases
/-- Analytical cover probability after the change of measure on Y. -/
def p : ℚ := 91 / 250
def shade : ℚ := 82787 / 299875
def toll : ℚ := 12351 / 100000
def A : ℚ := rho * (3 + 1289 * v / 1000)
/-- Cubic-upper-bound refinement of the log prefactor coefficient:
`alpha = cub(u)` bounds `log (1 + u)`, and `bY = cub(δρ/(1+u)) + 2·cub(v)` bounds the
focal log excess, where `cub z = z - z²/2 + z³/3 ≥ log (1 + z)` (see `log_one_add_le`). -/
def alpha : ℚ := u - u ^ 2 / 2 + u ^ 3 / 3
def cub (z : ℚ) : ℚ := z - z ^ 2 / 2 + z ^ 3 / 3
def bY : ℚ := cub (((2 / 3) * u * (1 / p - 1) + w) / (1 + u)) + 2 * cub v
def gamma : ℚ := rho / 4 - (bY + toll) / (4*d)
def a0 : ℚ := 1 / (4*d)
-- `51/8` is `mGen = mu - 4` (see `ChenResidualExcessM.mGen`, which imports this
-- file, so the literal is used here to avoid a cycle).  `epsilon_eq` in
-- `ChenResidualExcessM` identifies `epsilon` with `mGen * rho / (4*kappa) + alpha / (4*d)`.
def epsilon : ℚ := (51 / 8) * rho / (4*kappa) + alpha / (4*d)
def loss (x : ℚ) : ℚ := epsilon + K * (1 - rho) * tau / 4 + (K / boost * (boost / 4 * ((1 - rho) * tau) + (boost + 1/20) * rho / kappa)) / (x - 1)
def slack (x : ℚ) : ℚ := (1 - h) * (gamma * (1 - 33/4000) - loss x)
def coeff (x : ℚ) : ℚ := (1 - boost) * ((x - 1) / x) ^ 2 * boost * slack x / (phases * (theta - 1) * K)

def incumbent : ℚ := 165971304277649481670619 / 324956758716416046811841770291200
def shea : ℚ := 4084754449786906742230661 / 8009094702029267287249256448000000

theorem p_eq : p = 91 / 250 := by decide +kernel

theorem shade_cover : shade + (1 - shade) * t = p := by decide +kernel

theorem p_gt : (3 / 4 : ℚ) ^ 4 < p := by decide +kernel
theorem binom_partial {y : ℚ} (hy : 0 ≤ y) {n K : ℕ} (hK : K ≤ n) :
    (∑ k ∈ range (K + 1), y ^ k * (Nat.choose n k : ℚ)) ≤ (1 + y) ^ n := by
  have hsub : range (K + 1) ⊆ range (n + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have hterm : ∀ k ∈ range (n + 1), (0 : ℚ) ≤ y ^ k * 1 ^ (n - k) * (Nat.choose n k : ℚ) := by
    intro k _
    positivity
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (s := range (K + 1))
    (f := fun k => y ^ k * 1 ^ (n - k) * (Nat.choose n k : ℚ)) (fun x hx _ => hterm x hx)
  rw [show (1 + y : ℚ) ^ n = ∑ k ∈ range (n + 1), y ^ k * 1 ^ (n - k) * (Nat.choose n k : ℚ) from by
    rw [add_comm (1 : ℚ) y, add_pow]]
  refine le_trans ?_ hle
  apply Finset.sum_le_sum
  intro k _
  simp

theorem base_gt_13942120 : (24000000 / 100000 : ℚ) < B := by
  have hBdef : B = (536871000 / 536870912 : ℚ) ^ 33554432 := rfl
  rw [hBdef]
  have hx : (0 : ℚ) ≤ 88 / 536870912 := by norm_num
  have h1 : (536871000 / 536870912 : ℚ) = 1 + 88 / 536870912 := by norm_num
  have hblock : (∑ k ∈ range 7, (88 / 536870912 : ℚ) ^ k * (Nat.choose 8192 k : ℚ)) ≤ (1 + 88 / 536870912) ^ 8192 :=
    binom_partial hx (by norm_num)
  have hc0 : Nat.choose 8192 0 = 1 := by decide
  have hc1 : Nat.choose 8192 1 = 8192 := by decide
  have hc2 : Nat.choose 8192 2 = 33550336 := by decide
  have hc3 : Nat.choose 8192 3 = 91592417280 := by decide
  have hc4 : Nat.choose 8192 4 = 187512576276480 := by decide
  have hc5 : Nat.choose 8192 5 = 307070594910363648 := by decide
  have hc6 : Nat.choose 8192 6 = 418997826755191197696 := by decide
  have hs1c : (1 + 11 / 8192 : ℚ) ≤ ∑ k ∈ range 7, (88 / 536870912 : ℚ) ^ k * (Nat.choose 8192 k : ℚ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    norm_num
  have hfact : (33554432 : ℕ) = 8192 * 4096 := by norm_num
  rw [h1, hfact, pow_mul]
  have h2 := binom_partial (show (0 : ℚ) ≤ 11 / 8192 by norm_num) (n := 4096) (K := 21) (by norm_num)
  have hd0 : Nat.choose 4096 0 = 1 := by decide
  have hd1 : Nat.choose 4096 1 = 4096 := by decide
  have hd2 : Nat.choose 4096 2 = 8386560 := by decide
  have hd3 : Nat.choose 4096 3 = 11444858880 := by decide
  have hd4 : Nat.choose 4096 4 = 11710951848960 := by decide
  have hd5 : Nat.choose 4096 5 = 9584242993188864 := by decide
  have hd6 : Nat.choose 4096 6 = 6534856347522607104 := by decide
  have hd7 : Nat.choose 4096 7 = 3818223208766780436480 := by decide
  have hd8 : Nat.choose 4096 8 = 1951589337580920650595840 := by decide
  have hd9 : Nat.choose 4096 9 = 886455245781200402181754880 := by decide
  have hd10 : Nat.choose 4096 10 = 362294258950776604371683219456 := by decide
  have hd11 : Nat.choose 4096 11 = 134575849279352109587517966790656 := by decide
  have hd12 : Nat.choose 4096 12 = 45811862025512780638750907861652480 := by decide
  have hd13 : Nat.choose 4096 13 = 14391972654784168932973746746691440640 := by decide
  have hd14 : Nat.choose 4096 14 = 4197316024963125839523700569052939438080 := by decide
  have hd15 : Nat.choose 4096 15 = 1142229600926631978462383048191606585749504 := by decide
  have hd16 : Nat.choose 4096 16 = 291339937586349069006561576229371654777732864 := by decide
  have hd17 : Nat.choose 4096 17 = 69921585020723776561574778295049197146655887360 := by decide
  have hd18 : Nat.choose 4096 18 = 15845008072196238033036862259194759731178298030080 := by decide
  have hd19 : Nat.choose 4096 19 = 3400839100969276773617069699631380535986584177192960 := by decide
  have hd20 : Nat.choose 4096 20 = 693261050732587070301839658269856922260865184520784896 := by decide
  have hd21 : Nat.choose 4096 21 = 134558668704096423740490402243235086435013642481272344576 := by decide
  have hlevel2 : (24000000 / 100000 : ℚ) < ∑ j ∈ range 22, (11 / 8192 : ℚ) ^ j * (Nat.choose 4096 j : ℚ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21]
    norm_num
  refine lt_of_lt_of_le hlevel2 (le_trans h2 ?_)
  apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 + 11 / 8192)
  refine le_trans hs1c hblock

theorem base_gt : 139 < B := lt_trans (show (139 : ℚ) < 24000000 / 100000 by norm_num) base_gt_13942120
theorem new_base_gt : 239 < B := lt_trans (show (239 : ℚ) < 24000000 / 100000 by norm_num) base_gt_13942120
theorem phase_denominator : phases * (theta - 1) = 88 / 16 := by decide +kernel
theorem generator_power : A ^ 8 * p ^ 83 < (u * v) ^ 8 := by decide +kernel
theorem witness_power : (1 - p) ^ 8 * p ^ 84 < (w * v) ^ 8 := by decide +kernel
theorem decay_pos : 0 < d := by decide +kernel
theorem decay_gt : 4 * bY / rho < d := by decide +kernel
theorem gamma_pos : 0 < gamma := by decide +kernel
theorem gamma_le : gamma ≤ rho / 4 := by decide +kernel
theorem slack_139_pos : 0 < slack 239 := by decide +kernel
theorem cancel_max_branch : (1 - boost) * (gamma * kappa + a0) / K ≤ 1 / 4 := by decide +kernel

theorem parameter_domains :
    4 ≤ kappa ∧ 1 < theta ∧ 0 < phases ∧
    rho ∈ Set.Ioo 0 1 ∧ h ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧
    u ∈ Set.Ioo 0 1 ∧ w ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
    1 / 4 < mu ∧ 0 < nu ∧ 8 * mu = 83 ∧ 8 * nu = 84 := by
  change 4 ≤ kappa ∧ 1 < theta ∧ 0 < phases ∧
    (0 < rho ∧ rho < 1) ∧ (0 < h ∧ h < 1) ∧ (0 < t ∧ t < 1) ∧
    (0 < u ∧ u < 1) ∧ (0 < w ∧ w < 1) ∧ (0 < v ∧ v < 1) ∧
    1 / 4 < mu ∧ 0 < nu ∧ 8 * mu = 83 ∧ 8 * nu = 84
  decide +kernel

/-- Bit lengths for exact dyadic thresholds; this does not assert the seed-law implementation. -/
theorem seed_lengths (n : ℕ) :
    rho = 131 / 2 ^ 8 ∧ h = 33 / 2 ^ 8 ∧ t = 31840 / 2 ^ 18 ∧ 1 - t = 230304 / 2 ^ 18 ∧
    (8 + 8 + 2 * 18 + 1) * n + (25 + 1 + 1) = 53 * n + 27 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

private theorem mass_pos : 0 < K / boost * (boost / 4 * ((1 - rho) * tau) + (boost + 1/20) * rho / kappa) := by decide +kernel
private theorem one_sub_h_pos : 0 < 1 - h := by decide +kernel
private theorem h_pos : 0 < h := by decide +kernel

theorem slack_strictMono : StrictMonoOn slack (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx' : 0 < x - 1 := sub_pos.mpr hx
  have hdiv : (K / boost * (boost / 4 * ((1 - rho) * tau) + (boost + 1/20) * rho / kappa)) / (y - 1) < (K / boost * (boost / 4 * ((1 - rho) * tau) + (boost + 1/20) * rho / kappa)) / (x - 1) :=
    div_lt_div_of_pos_left mass_pos hx' (sub_lt_sub_right hxy 1)
  have hl : loss y < loss x := by
    unfold loss
    exact add_lt_add_right hdiv (epsilon + K * (1 - rho) * tau / 4) |>.trans_le (by rw [add_comm])
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left
    hl (gamma * (1 - 33/4000))) one_sub_h_pos

theorem beta_sq_strictMono : StrictMonoOn (fun x : ℚ => ((x - 1) / x) ^ 2) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := hx
  have hy1 : 1 < y := hy
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hy0 : 0 < y := lt_trans zero_lt_one hy1
  have hd : (x - 1) / x < (y - 1) / y := by
    rw [div_lt_div_iff₀ hx0 hy0]
    nlinarith
  exact pow_lt_pow_left₀ hd (div_nonneg (sub_nonneg.mpr hx1.le) hx0.le) (by decide +kernel)

theorem coeff_strictMono : StrictMonoOn coeff (Set.Ici 239) := by
  intro x hx y hy hxy
  have hx1 : x ∈ Set.Ioi (1 : ℚ) := lt_of_lt_of_le (by decide +kernel : (1 : ℚ) < 239) hx
  have hy1 : y ∈ Set.Ioi (1 : ℚ) := lt_trans hx1 hxy
  have hsx : 0 < slack x := slack_139_pos.trans_le
    (slack_strictMono.monotoneOn (by decide +kernel : (239 : ℚ) ∈ Set.Ioi 1) hx1 hx)
  have hc : 0 < (1 - boost) * boost / (phases * (theta - 1) * K) := by decide +kernel
  have he (z : ℚ) : coeff z = ((1 - boost) * boost / (phases * (theta - 1) * K)) *
      (((z - 1) / z) ^ 2 * slack z) := by unfold coeff; ring
  rw [he, he]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul'' (beta_sq_strictMono hx1 hy1 hxy) (slack_strictMono hx1 hy1 hxy)
      (sq_nonneg _) hsx.le) hc

theorem slack_B_pos : 0 < slack B := slack_139_pos.trans
  (slack_strictMono (by decide +kernel : (239 : ℚ) ∈ Set.Ioi 1) (lt_trans (by decide +kernel) new_base_gt) new_base_gt)

theorem coeff_gt_139 : coeff 239 < coeff B :=
  coeff_strictMono (show (239 : ℚ) ≤ 239 from le_rfl) new_base_gt.le new_base_gt

theorem coeff_gt_incumbent : incumbent < coeff B := lt_trans (by decide +kernel : incumbent < coeff 239) coeff_gt_139
theorem coeff_gt_shea : shea < coeff B := lt_trans (by decide +kernel : shea < incumbent) coeff_gt_incumbent
theorem incumbent_gt_baseline : (2 : ℚ)⁻¹ ^ 293 < incumbent := by decide +kernel
theorem coeff_gt_baseline : (2 : ℚ)⁻¹ ^ 293 < coeff B := incumbent_gt_baseline.trans coeff_gt_incumbent

end TightCorner


