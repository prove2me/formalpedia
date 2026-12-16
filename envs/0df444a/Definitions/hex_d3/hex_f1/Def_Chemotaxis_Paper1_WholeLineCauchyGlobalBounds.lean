-- Prove2me | Definitions.hex_d3.hex_f1.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalBounds
-- name    : Chemotaxis_Paper1_WholeLineCauchyGlobalBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:09.699035+00:00
-- url     : https://prove2.me/theorems/d3f1465e-0b97-5ecc-85dc-0acbd95eaab7
-- title:
--   Admissible parameter regime and constant upper barriers
-- statement:
--   Write $k=m+\gamma-1$. The admissible whole-line Cauchy regime permits $\chi\le0$ without a comparison between $\alpha$ and $k$. Its other branch requires $\chi\ge0$ and either $k<\alpha$ or $k=\alpha$ with the critical small-sensitivity condition. Define the parameter threshold $A$ to be $\max\{1,(1+\max\{\chi,0\})^{1/(\alpha-k)}\}$ when $k<\alpha$ and the critical ceiling otherwise. For a bounded uniformly continuous initial profile $u_0$ on $\mathbb R$, the stable ceiling is $C_0=\max\{\|u_0\|_\infty+1,A\}$. It exceeds both $\|u_0\|_\infty$ and every value $u_0(x)$, and in the admissible regime it is at least one.
--
--   When $\chi\ge0$ and $k<\alpha$, every $M\ge A$ satisfies $1+\max\{\chi,0\}M^k\le M^\alpha$. In the admissible regime the same non-strict inequality holds at $C_0$. More generally, throughout that regime, any $C\ge1$ satisfying the non-strict inequality gives the strict inequality at every $L>C$.
--   $$
--   1+\max\{\chi,0\}C^k\le C^\alpha
--   \quad\Longrightarrow\quad
--   1+\max\{\chi,0\}L^k<L^\alpha
--   \qquad (1\le C<L).
--   $$
--
--   These definitions and scalar inequalities specify a constant upper barrier above the initial profile and the strict first-contact margin at any larger level. The chemotactic power in that margin is $m+\gamma-1$.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyGlobalBounds.lean, lines 28-252, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_56.hex_b6.Def_Chemotaxis_Paper1_WavePositiveStrictMaximum
import Definitions.hex_71.hex_38.Def_Chemotaxis_Paper1_WholeLineCauchyBUC
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The parameter regime actually needed by the Cauchy ceiling argument.
For nonpositive sensitivity there is no relation between `alpha` and
`m + gamma - 1`. For positive sensitivity either the logistic exponent is
strictly larger, or the critical equality is accompanied by the paper's
small-sensitivity condition. -/
def WholeLineCauchyCeilingRegime (p : CMParams) : Prop :=
  p.χ ≤ 0 ∨
    (0 ≤ p.χ ∧
      (p.m + p.γ - 1 < p.α ∨
        (p.χ < 1 ∧ p.α = p.m + p.γ - 1)))
/-- Parameter-only upper threshold. In the supercritical branch it is the
explicit root which makes the higher logistic power dominate; in all other
branches it is the paper's critical ceiling `MChi`. -/
def wholeLineCauchyParameterCeiling (p : CMParams) : ℝ :=
  if p.m + p.γ - 1 < p.α then
    max 1
      ((1 + max p.χ 0) ^
        (1 / (p.α - (p.m + p.γ - 1))))
  else MChi p
/-- A canonical ceiling above both the initial BUC norm and the stable
constant-state threshold. -/
def wholeLineCauchyStableCeiling
    (p : CMParams) (u₀ : WholeLineBUC) : ℝ :=
  max (‖u₀‖ + 1) (wholeLineCauchyParameterCeiling p)
theorem wholeLineCauchyStableCeiling_gt_norm
    (p : CMParams) (u₀ : WholeLineBUC) :
    ‖u₀‖ < wholeLineCauchyStableCeiling p u₀ := by
  unfold wholeLineCauchyStableCeiling
  exact lt_of_lt_of_le (lt_add_one ‖u₀‖) (le_max_left _ _)
theorem wholeLineCauchyStableCeiling_initial_lt
    (p : CMParams) (u₀ : WholeLineBUC) (x : ℝ) :
    u₀.1 x < wholeLineCauchyStableCeiling p u₀ :=
  (WholeLineBUC.apply_le_norm u₀ x).trans_lt
    (wholeLineCauchyStableCeiling_gt_norm p u₀)
theorem wholeLineCauchyStableCeiling_one_le
    {p : CMParams} (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) :
    1 ≤ wholeLineCauchyStableCeiling p u₀ := by
  unfold wholeLineCauchyStableCeiling
  apply le_trans (b := wholeLineCauchyParameterCeiling p)
  · unfold wholeLineCauchyParameterCeiling
    split_ifs with hsuper
    · exact le_max_left _ _
    · rcases hregime with hχ | hpos
      · simp [MChi_eq_one_of_chi_nonpos p hχ]
      · rcases hpos.2 with hsuper' | hcritical
        · exact False.elim (hsuper hsuper')
        · exact one_le_MChi_of_chi_nonneg_lt_one
            p hpos.1 hcritical.1
  · exact le_max_right _ _
/-- The explicit supercritical threshold satisfies the scalar first-contact
margin. -/
theorem wholeLineCauchyParameterCeiling_margin_of_supercritical
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM : wholeLineCauchyParameterCeiling p ≤ M) :
    1 + max p.χ 0 * M ^ (p.m + p.γ - 1) ≤ M ^ p.α := by
  let q : ℝ := p.m + p.γ - 1
  have hq : 1 ≤ q := by
    dsimp [q]
    linarith [p.hm, p.hγ]
  have hd : 0 < p.α - q := by dsimp [q]; linarith
  have hbase : 0 ≤ 1 + max p.χ 0 := by positivity
  have hthreshold :
      max 1 ((1 + max p.χ 0) ^ (1 / (p.α - q))) ≤ M := by
    simpa [wholeLineCauchyParameterCeiling, hsuper, q] using hM
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hthreshold
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hroot :
      ((1 + max p.χ 0) ^ (1 / (p.α - q))) ^ (p.α - q) =
        1 + max p.χ 0 := by
    rw [one_div, Real.rpow_inv_rpow hbase hd.ne']
  have hrootM :
      (1 + max p.χ 0) ^ (1 / (p.α - q)) ≤ M :=
    (le_max_right _ _).trans hthreshold
  have hpowGap : 1 + max p.χ 0 ≤ M ^ (p.α - q) := by
    rw [← hroot]
    exact Real.rpow_le_rpow
      (Real.rpow_nonneg hbase _) hrootM hd.le
  have hpowQ : 1 ≤ M ^ q :=
    Real.one_le_rpow hM1 (zero_le_one.trans hq)
  have hfactor : M ^ p.α = M ^ q * M ^ (p.α - q) := by
    rw [← Real.rpow_add hMpos]
    congr 1
    ring
  rw [max_eq_left hχ, hfactor]
  calc
    1 + p.χ * M ^ q ≤ M ^ q + p.χ * M ^ q := by linarith
    _ = M ^ q * (1 + p.χ) := by ring
    _ ≤ M ^ q * M ^ (p.α - q) :=
      mul_le_mul_of_nonneg_left
        (by simpa [max_eq_left hχ] using hpowGap)
        (Real.rpow_nonneg hM0 _)
/-- The exact scalar inequality required by the constant upper-barrier
first-contact argument.  In particular, the chemotaxis exponent is
`m + gamma - 1`, not `gamma`. -/
theorem wholeLineCauchyStableCeiling_margin
    {p : CMParams} (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) :
    1 + max p.χ 0 *
        (wholeLineCauchyStableCeiling p u₀) ^ (p.m + p.γ - 1) ≤
      (wholeLineCauchyStableCeiling p u₀) ^ p.α := by
  let M := wholeLineCauchyStableCeiling p u₀
  have hM1 : 1 ≤ M := wholeLineCauchyStableCeiling_one_le hregime u₀
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  rcases hregime with hχ | hpos
  · have hpow : 1 ≤ M ^ p.α :=
      Real.one_le_rpow hM1 (zero_le_one.trans p.hα)
    simpa [max_eq_right hχ, M] using hpow
  · rcases hpos.2 with hsuper | hcritical
    · exact wholeLineCauchyParameterCeiling_margin_of_supercritical
        p hpos.1 hsuper (le_max_right _ _)
    · have hχ1 : p.χ < 1 :=
        hcritical.1
      have hden : 0 < 1 - p.χ := sub_pos.mpr hχ1
      have hMChi0 : 0 ≤ MChi p :=
        MChi_nonneg_of_chi_lt_one p hχ1
      have hMChiParam :
          MChi p = wholeLineCauchyParameterCeiling p := by
        simp [wholeLineCauchyParameterCeiling, hcritical.2]
      have hMChiM : MChi p ≤ M := by
        rw [hMChiParam]
        exact le_max_right _ _
      have hpow_le : (MChi p) ^ p.α ≤ M ^ p.α :=
        Real.rpow_le_rpow hMChi0 hMChiM (zero_le_one.trans p.hα)
      have hthreshold : 1 / (1 - p.χ) ≤ M ^ p.α := by
        rw [← MChi_rpow_alpha_eq_one_div_one_sub_chi p hpos.1 hχ1]
        exact hpow_le
      have hone : 1 ≤ (1 - p.χ) * (M ^ p.α) := by
        calc
          1 = (1 - p.χ) * (1 / (1 - p.χ)) := by
            field_simp
          _ ≤ (1 - p.χ) * (M ^ p.α) :=
            mul_le_mul_of_nonneg_left hthreshold hden.le
      rw [max_eq_left hpos.1, ← hcritical.2]
      nlinarith
/-- Any scalar ceiling satisfying the non-strict first-contact margin becomes
strict above the ceiling throughout the admissible regime. -/
theorem wholeLineCauchyCeiling_strict_margin_above
    {p : CMParams} (hregime : WholeLineCauchyCeilingRegime p)
    {C L : ℝ} (hC1 : 1 ≤ C)
    (hmargin :
      1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α)
    (hCL : C < L) :
    1 + max p.χ 0 * L ^ (p.m + p.γ - 1) < L ^ p.α := by
  let q : ℝ := p.m + p.γ - 1
  have hq : 0 < q := by
    dsimp [q]
    linarith [p.hm, p.hγ]
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hLpos : 0 < L := hCpos.trans hCL
  rcases hregime with hχ | hpos
  · have hpow : 1 < L ^ p.α :=
      Real.one_lt_rpow (hC1.trans_lt hCL) (by linarith [p.hα])
    simpa [max_eq_right hχ] using hpow
  · rcases hpos.2 with hsuper | hcritical
    · have hd : 0 < p.α - q := by dsimp [q]; linarith
      have hCqpos : 0 < C ^ q := Real.rpow_pos_of_pos hCpos _
      have hdiv :
          (1 + p.χ * C ^ q) / C ^ q ≤ C ^ p.α / C ^ q := by
        exact (div_le_div_iff_of_pos_right hCqpos).2 (by
          simpa [q, max_eq_left hpos.1] using hmargin)
      have hCscaled : C ^ (-q) + p.χ ≤ C ^ (p.α - q) := by
        rw [Real.rpow_sub hCpos, Real.rpow_neg hCpos.le]
        calc
          (C ^ q)⁻¹ + p.χ = (1 + p.χ * C ^ q) / C ^ q := by
            field_simp [ne_of_gt hCqpos]
          _ ≤ C ^ p.α / C ^ q := hdiv
      have hdecrease : L ^ (-q) < C ^ (-q) :=
        Real.rpow_lt_rpow_of_neg hCpos hCL (neg_lt_zero.mpr hq)
      have hincrease : C ^ (p.α - q) < L ^ (p.α - q) :=
        Real.rpow_lt_rpow hCpos.le hCL hd
      have hsumDecrease : L ^ (-q) + p.χ < C ^ (-q) + p.χ := by
        linarith
      have hscaled : L ^ (-q) + p.χ < L ^ (p.α - q) :=
        (hsumDecrease.trans_le hCscaled).trans hincrease
      have hLqpos : 0 < L ^ q := Real.rpow_pos_of_pos hLpos _
      have hmul := mul_lt_mul_of_pos_right hscaled hLqpos
      rw [max_eq_left hpos.1]
      calc
        1 + p.χ * L ^ q = (L ^ (-q) + p.χ) * L ^ q := by
          rw [add_mul, ← Real.rpow_add hLpos]
          norm_num
        _ < L ^ (p.α - q) * L ^ q := hmul
        _ = L ^ p.α := by
          rw [← Real.rpow_add hLpos]
          congr 1
          ring
    · have hχ1 : p.χ < 1 :=
        hcritical.1
      have hden : 0 < 1 - p.χ := sub_pos.mpr hχ1
      have hCpow_lt : C ^ p.α < L ^ p.α :=
        Real.rpow_lt_rpow hCpos.le hCL (by linarith [p.hα])
      have honeC : 1 ≤ (1 - p.χ) * C ^ p.α := by
        have hm := hmargin
        rw [max_eq_left hpos.1, ← hcritical.2] at hm
        nlinarith
      have honeL : 1 < (1 - p.χ) * L ^ p.α := by
        have hmul := mul_lt_mul_of_pos_left hCpow_lt hden
        linarith
      rw [max_eq_left hpos.1, ← hcritical.2]
      nlinarith
end Chemotaxis.Paper1
end
end


