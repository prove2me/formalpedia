-- Prove2me | solution 1 for Chemotaxis.Paper3.strong2MFloorCoefficient_exists_floor
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:26:51.799189+00:00
-- url     : https://prove2.me/submissions/5975d9f8-885e-4435-81b6-b09f9ed1ae48

import Definitions.hex_b5.hex_39.Def_Chemotaxis_Paper3_IntervalDomainMEntropyStrong2Global
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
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
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem solution
    (p : CM2Params) {uStar : ℝ}
    (hb : 0 < p.b) (hm : 1 ≤ p.m) (hβ : 1 ≤ p.β)
    (huStar : 0 < uStar)
    (hvAB : 0 ≤ vABLowerFormula p)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong2Formula p uStar) :
    ∃ floor, 0 ≤ floor ∧ (floor ≤ 0 ∨ floor < vABLowerFormula p) ∧
      0 < strong2MFloorCoefficient p uStar floor := by
  have h2β : (0 : ℝ) < 2 * p.β := by linarith
  set N : ℝ := p.χ₀ ^ 2 * p.ν ^ 2 * (2 * p.m - 1) * CAlphaGamma p.α p.γ *
    uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) with hNdef
  set B : ℝ := 16 * p.μ * p.b with hBdef
  have h2m : (0 : ℝ) < 2 * p.m - 1 := by linarith
  have hN0 : 0 ≤ N := by
    rw [hNdef]
    have hC := CAlphaGamma_pos p.hα p.hγ
    have hupow := Real.rpow_pos_of_pos huStar (2 * p.γ - p.α + 2 * p.m - 2)
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h2m.le) hC.le) hupow.le
  have hB : 0 < B := by
    rw [hBdef]
    exact mul_pos (mul_pos (by norm_num) p.hμ) hb
  have hcoeff_of : ∀ floor : ℝ, 0 ≤ floor →
      N < B * (1 + floor) ^ (2 * p.β) →
      0 < strong2MFloorCoefficient p uStar floor := by
    intro floor hfloor hlt
    have hbase : (0 : ℝ) < 1 + floor := by linarith
    have hden : 0 < 16 * p.μ * (1 + floor) ^ (2 * p.β) :=
      mul_pos (mul_pos (by norm_num) p.hμ)
        (Real.rpow_pos_of_pos hbase _)
    unfold strong2MFloorCoefficient
    rw [sub_pos, div_lt_iff₀ hden]
    calc p.χ₀ ^ 2 * p.ν ^ 2 * (2 * p.m - 1) * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) = N := by rw [hNdef]
      _ < B * (1 + floor) ^ (2 * p.β) := hlt
      _ = p.b * (16 * p.μ * (1 + floor) ^ (2 * p.β)) := by
          rw [hBdef]; ring
  have hχsqrt : p.χ₀ < Real.sqrt
      (p.b * (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)))) := by
    unfold chiStrong2Formula at hχ
    exact (lt_min_iff.mp hχ).2
  have hsource : 0 < (2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
      uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) := by
    have hC := CAlphaGamma_pos p.hα p.hγ
    have hupow := Real.rpow_pos_of_pos huStar (2 * p.γ - p.α + 2 * p.m - 2)
    exact mul_pos (mul_pos (mul_pos h2m (sq_pos_of_pos p.hν)) hC) hupow
  have hvABbase : (0 : ℝ) < 1 + vABLowerFormula p := by linarith
  have hscale : 0 < 16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ :=
    mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos hvABbase _)) p.hμ
  have hR : 0 < p.b *
      (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2))) :=
    mul_pos hb (div_pos hscale hsource)
  have hχsq : p.χ₀ ^ 2 < p.b *
      (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2))) := by
    have hsq := Real.sq_sqrt hR.le
    nlinarith [Real.sqrt_nonneg (p.b *
      (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2))))]
  have hNvAB : N < B * (1 + vABLowerFormula p) ^ (2 * p.β) := by
    have h3 : p.χ₀ ^ 2 <
        p.b * (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ) /
          ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
            uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) := by
      rw [mul_div_assoc]
      exact hχsq
    have hmul := (lt_div_iff₀ hsource).mp h3
    calc N = p.χ₀ ^ 2 *
          ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
            uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) := by
            rw [hNdef]; ring
      _ < p.b * (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ) := hmul
      _ = B * (1 + vABLowerFormula p) ^ (2 * p.β) := by
            rw [hBdef]; ring
  by_cases hNB : N < B
  · refine ⟨0, le_rfl, Or.inl le_rfl, hcoeff_of 0 le_rfl ?_⟩
    have : ((1 : ℝ) + 0) ^ (2 * p.β) = 1 := by
      norm_num
    rw [this, mul_one]
    exact hNB
  · push Not at hNB
    have hvABpos : 0 < vABLowerFormula p := by
      by_contra hnot
      push Not at hnot
      have hvAB0 : vABLowerFormula p = 0 := le_antisymm hnot hvAB
      rw [hvAB0] at hNvAB
      have : ((1 : ℝ) + 0) ^ (2 * p.β) = 1 := by norm_num
      rw [this, mul_one] at hNvAB
      exact absurd hNvAB (not_lt.mpr hNB)
    set W : ℝ := (N / B) ^ (2 * p.β)⁻¹ with hWdef
    have hNB1 : 1 ≤ N / B := (one_le_div hB).mpr hNB
    have hW1 : 1 ≤ W := by
      calc (1 : ℝ) = 1 ^ (2 * p.β)⁻¹ := (Real.one_rpow _).symm
        _ ≤ (N / B) ^ (2 * p.β)⁻¹ :=
          Real.rpow_le_rpow (by norm_num) hNB1 (by positivity)
    have hWpow : W ^ (2 * p.β) = N / B := by
      rw [hWdef, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N / B),
        inv_mul_cancel₀ h2β.ne', Real.rpow_one]
    have hWlt : W < 1 + vABLowerFormula p := by
      by_contra hnot
      push Not at hnot
      have hpow : (1 + vABLowerFormula p) ^ (2 * p.β) ≤ W ^ (2 * p.β) :=
        Real.rpow_le_rpow hvABbase.le hnot h2β.le
      rw [hWpow] at hpow
      have : B * (1 + vABLowerFormula p) ^ (2 * p.β) ≤ N := by
        calc B * (1 + vABLowerFormula p) ^ (2 * p.β) ≤ B * (N / B) :=
            mul_le_mul_of_nonneg_left hpow hB.le
          _ = N := by field_simp
      exact absurd hNvAB (not_lt.mpr this)
    refine ⟨(W - 1 + vABLowerFormula p) / 2, ?_, ?_, ?_⟩
    · have : 0 ≤ W - 1 := by linarith
      linarith [hvABpos]
    · refine Or.inr ?_
      linarith
    · refine hcoeff_of _ (by linarith) ?_
      have hgt : W < 1 + (W - 1 + vABLowerFormula p) / 2 := by linarith
      have hWpos : (0 : ℝ) < W := lt_of_lt_of_le one_pos hW1
      have hpow : W ^ (2 * p.β) <
          (1 + (W - 1 + vABLowerFormula p) / 2) ^ (2 * p.β) :=
        Real.rpow_lt_rpow hWpos.le hgt h2β
      rw [hWpow] at hpow
      calc N = B * (N / B) := by field_simp
        _ < B * (1 + (W - 1 + vABLowerFormula p) / 2) ^ (2 * p.β) :=
          mul_lt_mul_of_pos_left hpow hB
