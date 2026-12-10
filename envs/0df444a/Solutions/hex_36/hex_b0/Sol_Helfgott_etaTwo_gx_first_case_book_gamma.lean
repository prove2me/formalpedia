-- Prove2me | solution 1 for Helfgott.etaTwo_gx_first_case_book_gamma
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T01:54:53.540916+00:00
-- url     : https://prove2.me/submissions/faeffdd2-db66-475a-a83f-5620fbf30db0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_a0.hex_61.Thm_Helfgott_etaTwo_first_case_core_book_v2_gamma
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
set_option maxHeartbeats 800000

open MeasureTheory
open Real
open scoped BigOperators Classical
open Helfgott

-- Reduction sketch for the corrected (true-gamma) first case.
-- Prerequisites passed as parameters:
--   hCore : first-case raw core bound (Open node etaTwo_first_case_core_book_v2)
--   hFr   : proved totient-ratio bound with true gamma (div_totient_lt_book)
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hr : 670 ≤ max 1 (|δ| / 8) * (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z (max 1 (|δ| / 8) * (q : ℝ)) * z := by
  have hCore0 := etaTwo_first_case_core_book_v2_gamma z δ a q α hz happrox hq1 hcop hqQ hδ hqT
  let d0 := max 2 (|δ| / 4) * (q : ℝ)
  let r := max 1 (|δ| / 8) * (q : ℝ)
  have hd0 : d0 = 2 * r := by
    dsimp [d0, r]
    rw [← mul_assoc, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hr0 : 0 < r := by
    dsimp [r]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hm : (0 : ℝ) < max 1 (|δ| / 8) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact mul_pos hm hq0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hcore := hCore0
  rw [show max 2 (|δ| / 4) * (q : ℝ) = 2 * r by exact hd0] at hcore
  have hqr : (q : ℝ) ≤ r := by
    dsimp [r]
    exact le_mul_of_one_le_left hq0.le (le_max_left _ _)
  have hFrR : (q : ℝ) / Nat.totient q < FrbookGamma r := by
    have hb := div_totient_lt_book (q := q) hq1 (by linarith : 3 ≤ r) hqr
    simpa [FrbookGamma] using hb
  have htotpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hF' : (q : ℝ) < FrbookGamma r * Nat.totient q := by
    rw [div_lt_iff₀ htotpos] at hFrR
    simpa using hFrR
  have hF0 : 0 < FrbookGamma r := by
    unfold FrbookGamma
    have hloglog : 0 < Real.log (Real.log r) := by
      have hlogr : 1 < Real.log r := by
        rw [Real.lt_log_iff_exp_lt hr0]
        exact Real.exp_one_lt_d9.trans_le (by linarith : (2.7182818286 : ℝ) ≤ r)
      exact Real.log_pos hlogr
    positivity
  have hδ₀q : max 2 (|δ| / 4) = 2 * r / (q : ℝ) := by
    rw [← hd0]
    dsimp [d0]
    field_simp
  have hδ_bound : |δ| ≤ 4 * z ^ (1 / 3 : ℝ) / (3 * (q : ℝ)) := by
    have hzpos : 0 < z := by linarith
    rw [abs_div, abs_of_pos hzpos] at hδ
    have hmul := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ z)
    rw [div_mul_cancel₀ _ hzpos.ne'] at hmul
    have hz23 : 0 < z ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hzpos _
    field_simp at hmul
    have hzsplit : z ^ (1 / 3 : ℝ) * z ^ (2 / 3 : ℝ) = z := by
      rw [← Real.rpow_add hzpos]
      norm_num
    have hqpos' : 0 < (q : ℝ) := hq0
    rw [le_div_iff₀ (by positivity : 0 < 3 * (q : ℝ))]
    nlinarith [hmul, hzsplit]
  have h2r_le : 2 * r ≤ z ^ (1 / 3 : ℝ) / 3 := by
    dsimp [r]
    rcases le_total (1 : ℝ) (|δ| / 8) with hle | hle
    · rw [max_eq_right hle]
      have hb := div_le_div_of_nonneg_right hδ_bound (by norm_num : (0 : ℝ) ≤ 8)
      have hb2 : |δ| / 8 * (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 := by
        have hqpos' : 0 < (q : ℝ) := hq0
        have hmul := mul_le_mul_of_nonneg_right hb hqpos'.le
        field_simp at hmul ⊢
        nlinarith [hmul]
      nlinarith [hb2]
    · rw [max_eq_left hle]
      nlinarith [hqT]
  have hRnonneg : 0 ≤ Rbook z (2 * r) := by
    unfold Rbook
    have h4 : 0 < Real.log (4 * (2 * r)) := Real.log_pos (by linarith : (1 : ℝ) < 4 * (2 * r))
    have hb : 1 < 9 * z ^ (1 / 3 : ℝ) / (2.004 * (2 * r)) := by
      rw [one_lt_div (by positivity)]
      nlinarith [h2r_le]
    have hbpos : 0 < Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * (2 * r))) := Real.log_pos hb
    have hinner : 0 ≤ Real.log (4 * (2 * r)) /
        (2 * Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * (2 * r)))) := by positivity
    have hlog1 : 0 ≤ Real.log (1 + Real.log (4 * (2 * r)) /
        (2 * Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * (2 * r))))) :=
      Real.log_nonneg (by linarith)
    nlinarith
  have hlog2r : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * r)
  have hA2r : 0 ≤ Rbook z (2 * r) * Real.log (2 * r) + 0.8764 := by nlinarith
  have t1 : (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) /
        √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * z ≤
      (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(FrbookGamma r) /
        √(2 * r) * z := by
    gcongr ?_ * z
    rw [div_le_div_iff₀ (by rw [hδ₀q]; positivity) (by positivity), mul_assoc,
      ← Real.sqrt_mul hF0.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hA2r
    rw [hδ₀q, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hq0]
    have hmul := mul_lt_mul_of_pos_left hF' (by linarith : (0 : ℝ) < 2 * r)
    nlinarith
  have hL : (q : ℝ) / (Nat.totient q : ℝ) *
        (13 / 4 * Real.log (2 * r) + 7.82) + 13.66 * Real.log (2 * r) + 37.55 ≤
      FrbookGamma r * (13 / 4 * Real.log (2 * r) + 7.82) +
        13.66 * Real.log (2 * r) + 37.55 := by
    have hqle : (q : ℝ) / (Nat.totient q : ℝ) ≤ FrbookGamma r := le_of_lt hFrR
    have hlognonneg : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * r)
    have hcoef : 0 ≤ 13 / 4 * Real.log (2 * r) + 7.82 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hqle hcoef
    linarith
  have t3 : 2 * z / (2 * r) *
        ((q : ℝ) / (Nat.totient q : ℝ) *
            (13 / 4 * Real.log (2 * r) + 7.82) +
          13.66 * Real.log (2 * r) + 37.55) ≤
      Lgbook (2 * r) / r * z := by
    unfold Lgbook
    rw [show 2 * r / 2 = r by ring]
    rw [show 2 * z / (2 * r) = z / r by field_simp]
    have hzdiv_nonneg : 0 ≤ z / r := by positivity
    have hmul := mul_le_mul_of_nonneg_right hL hzdiv_nonneg
    ring_nf at hmul ⊢
    exact hmul
  have hz0 : 0 < z := by linarith
  have t4 : z ^ (5 / 6 : ℝ) = z ^ (-1 / 6 : ℝ) * z := by
    conv_lhs => rw [show (5 / 6 : ℝ) = -1 / 6 + 1 by norm_num]
    rw [Real.rpow_add hz0, Real.rpow_one]
  rw [t4] at hcore
  change ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z r * z
  have ht2 : 2.511 * z / √(2 * r) ≤ (2.511 / √(2 * r)) * z := by
    ring_nf
    exact le_rfl
  have ht4 : 3.8 * (z ^ (-1 / 6 : ℝ) * z) ≤ (3.8 * z ^ (-1 / 6 : ℝ)) * z := by
    ring_nf
    exact le_rfl
  have hsum : (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) /
        √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * z +
      2.511 * z / √(2 * r) +
      2 * z / (2 * r) *
        ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log (2 * r) + 7.82) +
          13.66 * Real.log (2 * r) + 37.55) +
      3.8 * (z ^ (-1 / 6 : ℝ) * z) ≤
      (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(FrbookGamma r) / √(2 * r) * z +
      (2.511 / √(2 * r)) * z + (Lgbook (2 * r) / r) * z +
      (3.8 * z ^ (-1 / 6 : ℝ)) * z := by
    exact add_le_add (add_le_add (add_le_add t1 ht2) t3) ht4
  calc
    ‖coordinatedExpSum etaTwo z α‖ ≤
      (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) /
          √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * z +
        2.511 * z / √(2 * r) +
        2 * z / (2 * r) *
          ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log (2 * r) + 7.82) +
            13.66 * Real.log (2 * r) + 37.55) +
        3.8 * (z ^ (-1 / 6 : ℝ) * z) := hcore
    _ ≤ (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(FrbookGamma r) / √(2 * r) * z +
        (2.511 / √(2 * r)) * z + (Lgbook (2 * r) / r) * z +
        (3.8 * z ^ (-1 / 6 : ℝ)) * z := hsum
    _ = gxbook z r * z := by
      unfold gxbook
      ring
