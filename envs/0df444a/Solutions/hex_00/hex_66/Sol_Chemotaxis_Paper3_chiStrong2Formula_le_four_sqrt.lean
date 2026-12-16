-- Prove2me | solution 1 for Chemotaxis.Paper3.chiStrong2Formula_le_four_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:08.571073+00:00
-- url     : https://prove2.me/submissions/fdf7664e-0db1-46d8-97dc-f1a693743426

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
lemma positiveEquilibrium_snd_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).2 := by
  change 0 < p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ)
    (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _) _)
lemma positiveEquilibrium_fst_rpow_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 ^ p.α = p.a / p.b := by
  change ((p.a / p.b) ^ (1 / p.α)) ^ p.α = p.a / p.b
  rw [← Real.rpow_mul (div_pos hab.1 hab.2).le]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  field_simp [hα_ne]
  rw [Real.rpow_one]
lemma CAlphaGamma_pos {alpha gamma : ℝ}
    (halpha : 0 < alpha) (_hgamma : 0 < gamma) :
    0 < CAlphaGamma alpha gamma := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    exact div_pos
      (sq_pos_of_ne_zero (by linarith : alpha + 1 ≠ 0))
      (by positivity)
  · rw [if_neg halpha_lt]
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      norm_num
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      exact div_pos
        (sq_pos_of_ne_zero (by linarith : gamma ≠ 0))
        (by linarith)
lemma one_le_CAlphaGamma_mul_alpha_div_gamma_sq
    {alpha gamma : ℝ} (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) :
    1 ≤ CAlphaGamma alpha gamma * alpha / gamma ^ 2 := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    have hgamma_le : gamma ≤ (alpha + 1) / 2 := by linarith
    have hsq : gamma ^ 2 ≤ (alpha + 1) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((alpha + 1) / 2 - gamma)]
    rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
    calc
      1 * gamma ^ 2 = gamma ^ 2 := by ring
      _ ≤ (alpha + 1) ^ 2 / 4 := hsq
      _ = ((alpha + 1) ^ 2 / (4 * alpha)) * alpha := by
        field_simp [ne_of_gt halpha]
  · rw [if_neg halpha_lt]
    have halpha_ge : 1 ≤ alpha := le_of_not_gt halpha_lt
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
      nlinarith [sq_nonneg (gamma - 1)]
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
      have hden_pos : 0 < 2 * gamma - 1 := by linarith
      rw [div_mul_eq_mul_div]
      rw [le_div_iff₀ hden_pos]
      nlinarith
lemma vABLowerFormula_pos
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    (hm : 1 ≤ p.m) :
    0 < vABLowerFormula p := by
  unfold vABLowerFormula
  by_cases hm_eq : p.m = 1
  · rw [if_pos hm_eq]
    exact mul_pos (div_pos p.hν p.hμ)
      (Real.rpow_pos_of_pos (div_pos ha (mul_pos (by norm_num) hb)) _)
  · rw [if_neg hm_eq]
    have hm_gt : 1 < p.m := lt_of_le_of_ne hm (fun h => hm_eq h.symm)
    have hbase : 0 < p.a / (2 * p.b) :=
      div_pos ha (mul_pos (by norm_num) hb)
    have hpow :
        0 <
          (p.a / (2 * p.b)) ^
            max (1 / (p.m - 1)) (1 / p.α) :=
      Real.rpow_pos_of_pos hbase _
    have hmin :
        0 <
          min 1
            ((p.a / (2 * p.b)) ^
              max (1 / (p.m - 1)) (1 / p.α)) :=
      lt_min zero_lt_one hpow
    exact mul_pos (div_pos p.hν p.hμ)
      (Real.rpow_pos_of_pos hmin _)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)
/-- The common positive prefactor `A = (1+v*)^β / (νγ u*^{m+γ−1})`. -/
 lemma paperPrefactor_pos
    (p : CM2Params) {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    0 < (1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1)) :=
  div_pos
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
    (mul_pos (mul_pos p.hν p.hγ) (Real.rpow_pos_of_pos huStar _))
/-- `a = b · (u*)^α` at the positive equilibrium. -/
 lemma a_eq_b_mul_rpow
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.a = p.b * (positiveEquilibrium p hab).1 ^ p.α := by
  rw [positiveEquilibrium_fst_rpow_alpha p hab]
  field_simp [ne_of_gt hab.2]
/-- **`vABLowerFormula p ≤ v*`** at the positive equilibrium, unconditionally.
Both use base `≤` a power of `a/b`: for `m=1`, `(a/(2b))^{γ/α} ≤ (a/b)^{γ/α}` since
`a/(2b) ≤ a/b`; for `m≠1`, `min(1,(a/(2b))^E)^γ ≤ ((a/b)^{1/α})^γ` by splitting on
whether `(a/b)^{1/α} ≥ 1` (then `min ≤ 1`) or `< 1` (then `a/(2b) < 1`, and
`(a/(2b))^E ≤ (a/(2b))^{1/α} ≤ (a/b)^{1/α}` from `E ≥ 1/α` and base monotonicity). -/
theorem vABLowerFormula_le_positiveEquilibrium_snd
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) :
    vABLowerFormula p ≤ (positiveEquilibrium p hab).2 := by
  have _ := hm
  have hνμ : 0 < p.ν / p.μ := div_pos p.hν p.hμ
  have hab2 : 0 < p.a / (2 * p.b) := div_pos hab.1 (by linarith [hab.2])
  have habp : 0 < p.a / p.b := div_pos hab.1 hab.2
  have hle : p.a / (2 * p.b) ≤ p.a / p.b := by
    apply div_le_div_of_nonneg_left hab.1.le hab.2
    linarith [hab.2]
  -- v* = (ν/μ)·((a/b)^{1/α})^γ, with base `t := (a/b)^{1/α} > 0`.
  change vABLowerFormula p ≤ p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  set t := (p.a / p.b) ^ (1 / p.α) with ht_def
  have ht_pos : 0 < t := Real.rpow_pos_of_pos habp _
  unfold vABLowerFormula
  by_cases hm_eq : p.m = 1
  · rw [if_pos hm_eq]
    refine mul_le_mul_of_nonneg_left ?_ hνμ.le
    -- `(a/(2b))^{γ/α} ≤ ((a/b)^{1/α})^γ = (a/b)^{γ/α}`.
    have hrw : (t ^ p.γ) = (p.a / p.b) ^ (p.γ / p.α) := by
      rw [ht_def, ← Real.rpow_mul habp.le]
      congr 1; ring
    rw [hrw]
    exact Real.rpow_le_rpow hab2.le hle (div_nonneg p.hγ.le p.hα.le)
  · rw [if_neg hm_eq]
    refine mul_le_mul_of_nonneg_left ?_ hνμ.le
    set E := max (1 / (p.m - 1)) (1 / p.α) with hE
    have hα_inv_le_E : 1 / p.α ≤ E := le_max_right _ _
    -- `min(1,(a/(2b))^E) ≤ t`, then raise both sides to the power `γ`.
    have hmin_le_t : min 1 ((p.a / (2 * p.b)) ^ E) ≤ t := by
      by_cases ht1 : 1 ≤ t
      · exact (min_le_left _ _).trans ht1
      · have ht1' : t < 1 := lt_of_not_ge ht1
        refine (min_le_right _ _).trans ?_
        -- `t < 1` ⇒ `a/b < 1`.
        have hab_lt_one : p.a / p.b < 1 := by
          by_contra h
          have h : (1 : ℝ) ≤ p.a / p.b := not_lt.mp h
          have : (1 : ℝ) ≤ t :=
            ht_def ▸ Real.one_le_rpow h (div_nonneg zero_le_one p.hα.le)
          linarith
        have hab2_lt_one : p.a / (2 * p.b) < 1 := lt_of_le_of_lt hle hab_lt_one
        -- `(a/(2b))^E ≤ (a/(2b))^{1/α} ≤ (a/b)^{1/α} = t`.
        calc (p.a / (2 * p.b)) ^ E
            ≤ (p.a / (2 * p.b)) ^ (1 / p.α) :=
              Real.rpow_le_rpow_of_exponent_ge hab2 hab2_lt_one.le hα_inv_le_E
          _ ≤ (p.a / p.b) ^ (1 / p.α) :=
              Real.rpow_le_rpow hab2.le hle (div_nonneg zero_le_one p.hα.le)
          _ = t := ht_def.symm
    exact Real.rpow_le_rpow (le_min zero_le_one (Real.rpow_pos_of_pos hab2 _).le)
      hmin_le_t p.hγ.le
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)

theorem solution
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m)
    (hαγ : 2 * p.γ ≤ p.α + 1) :
    chiStrong2Formula p (positiveEquilibrium p hab).1 ≤
      ((1 + (positiveEquilibrium p hab).2) ^ p.β /
          (p.ν * p.γ * (positiveEquilibrium p hab).1 ^ (p.m + p.γ - 1))) *
        (4 * Real.sqrt (p.a * p.α * p.μ)) := by
  set uStar := (positiveEquilibrium p hab).1 with hu
  set vStar := (positiveEquilibrium p hab).2 with hv
  have huStar : 0 < uStar := positiveEquilibrium_fst_pos p hab
  have hvStar : 0 < vStar := positiveEquilibrium_snd_pos p hab
  set A := (1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1)) with hA
  have hA_pos : 0 < A := paperPrefactor_pos p huStar hvStar.le
  have hΦ_nonneg : 0 ≤ A * (4 * Real.sqrt (p.a * p.α * p.μ)) :=
    mul_nonneg hA_pos.le (by positivity)
  unfold chiStrong2Formula
  -- `min chiBar X ≤ X ≤ floor`; reduce to the second argument.
  refine (min_le_right _ _).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨hΦ_nonneg, ?_⟩
  have hC : 0 < CAlphaGamma p.α p.γ := CAlphaGamma_pos p.hα p.hγ
  have h2m1 : 0 < 2 * p.m - 1 := by linarith
  have hνsq : 0 < p.ν ^ 2 := pow_pos p.hν 2
  have hγsq : 0 < p.γ ^ 2 := pow_pos p.hγ 2
  have haαμ_nonneg : 0 ≤ p.a * p.α * p.μ :=
    mul_nonneg (mul_nonneg p.ha p.hα.le) p.hμ.le
  have hCab : (1 : ℝ) ≤ CAlphaGamma p.α p.γ * p.α / p.γ ^ 2 :=
    one_le_CAlphaGamma_mul_alpha_div_gamma_sq p.hα p.hγ (by linarith)
  have hγ2_le : p.γ ^ 2 ≤ (2 * p.m - 1) * CAlphaGamma p.α p.γ * p.α := by
    rw [le_div_iff₀ hγsq] at hCab
    nlinarith [hCab, h2m1, hC, p.hα, sq_nonneg p.γ, mul_pos hC p.hα]
  -- `(1+vAB)^{2β} ≤ (1+v*)^{2β}` from `vAB ≤ v*`.
  have hvAB_pos : 0 < vABLowerFormula p := vABLowerFormula_pos p hab.1 hab.2 hm
  have hvAB_le : vABLowerFormula p ≤ vStar :=
    vABLowerFormula_le_positiveEquilibrium_snd p hab hm
  have hcoeff_le : (1 + vABLowerFormula p) ^ (2 * p.β) ≤ (1 + vStar) ^ (2 * p.β) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [p.hβ])
  have hcoeff_nonneg : 0 ≤ (1 + vABLowerFormula p) ^ (2 * p.β) :=
    Real.rpow_nonneg (by linarith) _
  have ha_eq : p.a = p.b * uStar ^ p.α := a_eq_b_mul_rpow p hab
  have hsq_sqrt : Real.sqrt (p.a * p.α * p.μ) ^ 2 = p.a * p.α * p.μ :=
    Real.sq_sqrt haαμ_nonneg
  have hβrpow : ((1 + vStar) ^ p.β) ^ 2 = (1 + vStar) ^ (2 * p.β) := by
    rw [← Real.rpow_natCast ((1 + vStar) ^ p.β) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  have huden_pos : 0 < uStar ^ (p.m + p.γ - 1) := Real.rpow_pos_of_pos huStar _
  have hu2_pos : 0 < uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) := Real.rpow_pos_of_pos huStar _
  have hurel : uStar ^ p.α * uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)
      = (uStar ^ (p.m + p.γ - 1)) ^ 2 := by
    rw [← Real.rpow_natCast (uStar ^ (p.m + p.γ - 1)) 2, ← Real.rpow_mul huStar.le,
      ← Real.rpow_add huStar]
    congr 1; ring
  -- squared-coefficient inequality `γ²(1+vAB)^{2β} ≤ (2m−1)Cα(1+v*)^{2β}`.
  have hkey : p.γ ^ 2 * (1 + vABLowerFormula p) ^ (2 * p.β)
      ≤ (2 * p.m - 1) * CAlphaGamma p.α p.γ * p.α * (1 + vStar) ^ (2 * p.β) := by
    calc p.γ ^ 2 * (1 + vABLowerFormula p) ^ (2 * p.β)
        ≤ p.γ ^ 2 * (1 + vStar) ^ (2 * p.β) :=
          mul_le_mul_of_nonneg_left hcoeff_le (sq_nonneg _)
      _ ≤ (2 * p.m - 1) * CAlphaGamma p.α p.γ * p.α * (1 + vStar) ^ (2 * p.β) :=
          mul_le_mul_of_nonneg_right hγ2_le (by positivity)
  have hDL_pos : 0 < (2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
      uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) :=
    mul_pos (mul_pos (mul_pos h2m1 hνsq) hC) hu2_pos
  have hexp : uStar ^ p.α * uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)
      = uStar ^ (p.m + p.γ - 1) * uStar ^ (p.m + p.γ - 1) := by
    rw [hurel]; ring
  have hΦsq : (A * (4 * Real.sqrt (p.a * p.α * p.μ))) ^ 2
      = (16 * p.b * p.α * p.μ * (1 + vStar) ^ (2 * p.β)) /
          (p.ν ^ 2 * p.γ ^ 2 * uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) := by
    rw [hA, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, hsq_sqrt, hβrpow, ha_eq]
    rw [div_mul_eq_mul_div, div_eq_div_iff
      (by positivity)
      (ne_of_gt (mul_pos (mul_pos hνsq hγsq) hu2_pos))]
    linear_combination
      (16 * p.b * p.α * p.μ * (1 + vStar) ^ (2 * p.β) * p.ν ^ 2 * p.γ ^ 2) * hexp
  rw [hΦsq]
  rw [show p.b * (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)))
      = (16 * p.b * p.μ * (1 + vABLowerFormula p) ^ (2 * p.β)) /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) by ring]
  rw [div_le_div_iff₀ hDL_pos (mul_pos (mul_pos hνsq hγsq) hu2_pos)]
  have hscale : 0 ≤ 16 * p.b * p.μ * (p.ν ^ 2 *
      uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) p.hb) p.hμ.le)
      (mul_nonneg hνsq.le hu2_pos.le)
  nlinarith [mul_le_mul_of_nonneg_left hkey hscale, hu2_pos, hνsq, hγsq,
    p.hb, p.hμ, hC, h2m1]
