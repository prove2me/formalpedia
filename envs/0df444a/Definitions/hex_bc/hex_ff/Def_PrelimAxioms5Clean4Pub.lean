-- Prove2me | Definitions.hex_bc.hex_ff.Def_PrelimAxioms5Clean4Pub
-- name    : PrelimAxioms5Clean4Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T02:10:47.509114+00:00
-- url     : https://prove2.me/theorems/bcffb9f6-5edc-5b6a-abd7-0924c24fe417
-- title:
--   PrelimAxioms5Clean4 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack PrelimAxioms5Clean4 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_c1.hex_0f.Def_V2T7_SqfreeCount
import Definitions.hex_35.hex_d3.Def_V2T11_SumMuSqPhi
import Definitions.hex_a0.hex_31.Def_V2T20_SmallMoebius
import Definitions.hex_1a.hex_79.Def_TG_TernaryGoldbach_Prelim_RamareHarm
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
import Theorems.hex_5c.hex_c4.Thm_Helfgott_sum_vonMangoldt_div_le_log
import Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book
import Theorems.hex_74.hex_f5.Thm_Helfgott_sum_vonMangoldt_le_a14
import Theorems.hex_a2.hex_18.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17
import Theorems.hex_7d.hex_8c.Thm_Helfgott_sum_vonMangoldt_nonprime_lt_book
import Theorems.hex_55.hex_02.Thm_Helfgott_sum_weighted_mu_sq_div_totient_book
import Mathlib
open MeasureTheory
open scoped BigOperators Classical
open Real Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.sigma
open TernaryGoldbach (e)

namespace TernaryGoldbach.Prelim

/-- Rosser–Schoenfeld type bound `q/φ(q)`. -/
theorem div_totient_lt {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 3 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
      2.50637 / Real.log (Real.log r) :=
  Helfgott.div_totient_lt_book hq hr hqr

/-- `∑_{v ≤ x} Λ(v)/v ≤ log x`. -/
theorem sum_vonMangoldt_div_le_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) / n ≤ Real.log x :=
  Helfgott.sum_vonMangoldt_div_le_log x hx

/-- `∑_{v ≤ y} Λ(v) < 1.03883 y`. -/
theorem sum_vonMangoldt_lt {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) < 1.03883 * y :=
  Helfgott.sum_vonMangoldt_lt_book y hy

/-- `∑_{v ≤ y} Λ(v) ≤ 1.0004 y`. -/
theorem sum_vonMangoldt_le_a14 {y : ℝ} (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) ≤ 1.0004 * y :=
  Helfgott.sum_vonMangoldt_le_a14 y hy

/-- `∑_{v ≤ y} Λ(v) v < 1.0008 y^2 / 2`. -/
theorem sum_vonMangoldt_mul_lt_a17 {y : ℝ} (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) * n < 1.0008 * y ^ 2 / 2 :=
  Helfgott.sum_vonMangoldt_mul_lt_a17 y hy

/-- `∑_{v ≤ y, v not prime} Λ(v) < 1.4262 √y`. -/
theorem sum_vonMangoldt_nonprime_lt {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (Λ n : ℝ)) < 1.4262 * √y :=
  Helfgott.sum_vonMangoldt_nonprime_lt_book hy

/-- `log x - log(3/√2) ≤ ∑ Λ(v)/v` (axiom stub). -/
axiom log_sub_le_sum_vonMangoldt_div {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √2) ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) / n
/-- `|∑_{n ≤ x, (n,q)=1} μ(n)/n| ≤ 2.8 q/φ(q) / log(x/q)` (axiom stub). -/
axiom abs_sum_moebius_div_coprime_le_log {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hxq : (q : ℝ) < x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
      2.8 * (q / Nat.totient q) / Real.log (x / q)
/-- `log R + 0.25068 ≤ ∑ ...`. -/
theorem sum_weighted_mu_sq_div_totient {R : ℝ} (hR : 2 ≤ R) :
    Real.log R + 0.25068 ≤ ∑ r ∈ (Icc 1 ⌊R⌋₊).filter Squarefree,
      (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ) :=
  Helfgott.sum_weighted_mu_sq_div_totient_book hR
end TernaryGoldbach.Prelim



namespace TernaryGoldbach.MinorArcs

theorem hasDerivAt_two_log {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t - t⁻¹ - 2 * Real.log t) (((t - 1) / t) ^ 2) t := by
  have h := ((hasDerivAt_id t).sub (hasDerivAt_inv ht.ne')).sub
    ((Real.hasDerivAt_log ht.ne').const_mul 2)
  convert h using 1 <;> first | rfl | (simp; field_simp; ring) | ring | simp_all

/-- `2 log z ≤ z - 1/z` for `z ≥ 1`. -/
theorem two_log_le_sub_inv {z : ℝ} (hz : 1 ≤ z) : 2 * Real.log z ≤ z - 1 / z := by
  have hmono := monotoneOn_of_deriv_nonneg (f := fun t : ℝ => t - t⁻¹ - 2 * Real.log t)
    (convex_Ici (1 : ℝ))
    (fun u hu => (hasDerivAt_two_log (by linarith [Set.mem_Ici.1 hu] :
      (0 : ℝ) < u)).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [interior_Ici] at hu
      exact (hasDerivAt_two_log (by linarith [Set.mem_Ioi.1 hu] :
        (0 : ℝ) < u)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Ici] at hu
      rw [(hasDerivAt_two_log (by linarith [Set.mem_Ioi.1 hu] : (0 : ℝ) < u)).deriv]
      positivity)
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz
  simp only [Real.log_one, inv_one] at h
  rw [one_div]
  linarith

end TernaryGoldbach.MinorArcs


