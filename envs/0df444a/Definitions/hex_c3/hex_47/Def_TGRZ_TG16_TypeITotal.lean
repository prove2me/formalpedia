-- Prove2me | Definitions.hex_c3.hex_47.Def_TGRZ_TG16_TypeITotal
-- name    : TGRZ_TG16_TypeITotal
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T11:42:17.031144+00:00
-- url     : https://prove2.me/theorems/c3477bff-0dc8-5e44-9dcb-a21072a92c55
-- title:
--   Type I total estimate with the explicit 2.8 Moebius bound
-- statement:
--   typeI1_le and its unconditional instantiation, with the Moebius input given by the explicit 2.8 bound.

import Mathlib
import Definitions.hex_f2.hex_58.Def_TGRZ_TG14_TypeILogProof
import Definitions.hex_40.hex_63.Def_TGRZ_TG15d_LiouvilleBound
import Definitions.hex_d4.hex_0c.Def_TGRZ_TG16a_MuSum
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset Complex
open scoped ArithmeticFunction.Moebius
open TernaryGoldbach.Helfgott (eta2)

variable [Fact TernaryGoldbach.RamareMoebius]

theorem typeI1_le (hMoeb : ∀ {x : ℝ} {q : ℕ}, 1 ≤ q → (q : ℝ) < x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
      2.8 * (q / Nat.totient q) / Real.log (x / q)) {α x δ Q₀ U : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q₀)
    (hU : √3 ≤ U) (hUx : U ≤ min (x / 4) (x / rexp 1)) (hUQ : U ≤ Q₀ / 2) :
    ‖typeILog α x U‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) *
          ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) +
        x / (2 * q) * logFourierBound δ * muBound U q +
        c₀ * (1 / 2 - 2 / π ^ 2) * (U ^ 2 / (4 * q * x) * Real.log (rexp (1 / 2) * x / U) +
          1 / rexp 1) +
        bound_4_41 x q U := by
  have hle := lemma_4_2_3 h hU hUx (Or.inr hUQ)
  obtain ⟨hq, -, -, hδQ₀, hqQ₀⟩ := h
  have hU0 : 0 < U := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hU
  have hx : 0 < x := by have := hUx.trans (min_le_left _ _); linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- `M = U`.
  have hM : Mof x δ q U = U := by
    unfold Mof
    split_ifs with hδ
    · rfl
    · refine min_eq_right ?_
      have hδp : 0 < |δ| := abs_pos.2 hδ
      have hQ0 : 0 < Q₀ := lt_of_lt_of_le hq0 hqQ₀
      have hQ₀ : Q₀ ≤ x / (|δ| * q) := by
        rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)] at hδQ₀
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
  refine hle.trans ?_
  unfold bound_4_40
  rw [hM]
  have hUx' : U ≤ x := by have := hUx.trans (min_le_left _ _); linarith
  have hmi : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hA := abs_muSum_log_le hMoeb (x := x) hq hU0 hUx'
  have hB := abs_muSum_one_le hMoeb hq hU0
  have hF := norm_fourier_logeta2_half_le δ
  have hc : 0 ≤ x / (2 * q) := by positivity
  have hmb : 0 ≤ muBound U q := (abs_nonneg _).trans hB
  have h1 : x / (2 * q) * minInv c₀ (π * δ) *
      |muSum U q (2 * q) fun m => Real.log (x / (m * q))| ≤ x / (2 * q) * minInv c₀ (π * δ) *
        ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg hc hmi)
  have h2 : x / (2 * q) * ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ *
      |muSum U q (2 * q) fun _ => 1| ≤ x / (2 * q) * logFourierBound δ * muBound U q :=
    mul_le_mul (mul_le_mul_of_nonneg_left hF hc) hB (abs_nonneg _)
      (mul_nonneg hc ((norm_nonneg _).trans hF))
  linarith

/-- The first-choice Type I estimate with the Moebius input discharged by the explicit 2.8 bound. -/
theorem typeI1_le_of_moebius {α x δ Q₀ U : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q₀)
    (hU : √3 ≤ U) (hUx : U ≤ min (x / 4) (x / rexp 1)) (hUQ : U ≤ Q₀ / 2) :
    ‖typeILog α x U‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) *
          ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) +
        x / (2 * q) * logFourierBound δ * muBound U q +
        c₀ * (1 / 2 - 2 / π ^ 2) * (U ^ 2 / (4 * q * x) * Real.log (rexp (1 / 2) * x / U) +
          1 / rexp 1) +
        bound_4_41 x q U := by
  refine typeI1_le (hMoeb := ?_) h hU hUx hUQ
  exact fun {x q} hq hqx => TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log hq hqx

end TernaryGoldbach.MinorArcs


