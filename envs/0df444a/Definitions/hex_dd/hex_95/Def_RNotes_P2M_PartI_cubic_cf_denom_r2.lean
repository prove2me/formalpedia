-- Prove2me | Definitions.hex_dd.hex_95.Def_RNotes_P2M_PartI_cubic_cf_denom_r2
-- name    : RNotes_P2M_PartI_cubic_cf_denom_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:33:26.900323+00:00
-- url     : https://prove2.me/theorems/dd951cb2-bf67-59c3-bd88-4ca359cdcdfd
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_denom
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_denom` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_denom of the rnote repository at 702b352d.

import Definitions.hex_35.hex_86.Def_RNotes_P2M_PartI_cubic_cf_s0_prod_r2
import Definitions.hex_99.hex_08.Def_RNotes_P2M_PartI_cubic_cf_s1_prod_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- Lemma 54: the denominator limit `(-q^2;q^2)_∞ S_0(q)` is nonzero. -/
theorem denominator_limit_ne_zero (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity (-(q^2)) (q^2) * S0 q ≠ 0 := by
  have hQ : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hQ6 : ‖q^6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hfac_neg : ∀ n : ℕ, RNotes.qPochhammerFactor (-q) (q^2) n ≠ 0 := by
    intro n
    rw [RNotes.qPochhammerFactor]
    have h : (-q) * (q^2)^n = -q^(2*n+1) := by
      rw [show (q^2)^n = q^(2*n) by rw [← pow_mul]]
      rw [neg_mul, ← pow_succ']
    rw [h, sub_neg_eq_add]
    exact one_add_pow_ne_zero_all q hq1 (2*n+1)
  have hfac_q3 : ∀ n : ℕ, RNotes.qPochhammerFactor (q^3) (q^6) n ≠ 0 := by
    intro n
    rw [RNotes.qPochhammerFactor]
    have h : q^3 * (q^6)^n = q^(6*n+3) := by
      rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
      rw [← pow_add]; congr 1; ring
    rw [h]
    exact one_sub_pow_ne_zero q hq1 (6*n+3) (by omega)
  have hfac_q6 : ∀ n : ℕ, RNotes.qPochhammerFactor (q^6) (q^6) n ≠ 0 := by
    intro n
    rw [RNotes.qPochhammerFactor]
    have h : q^6 * (q^6)^n = q^(6*(n+1)) := by
      rw [← pow_succ', ← pow_mul]
    rw [h]
    exact one_sub_pow_ne_zero q hq1 (6*(n+1)) (by omega)
  have hR : RNotes.qPochhammerInfinity (-q) (q^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero (-q) (q^2) hQ hfac_neg
  have hA : RNotes.qPochhammerInfinity (q^3) (q^6) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero (q^3) (q^6) hQ6 hfac_q3
  have hB : RNotes.qPochhammerInfinity (q^6) (q^6) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero (q^6) (q^6) hQ6 hfac_q6
  have hP : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 := (qPoch_inf_ne_zero (q^2) hQ).1
  have hS0 : S0 q ≠ 0 := by
    rw [S0_product q hq hq1]
    exact div_ne_zero (mul_ne_zero hR (mul_ne_zero (mul_ne_zero hA hA) hB)) hP
  exact mul_ne_zero (qPoch_inf_ne_zero (q^2) hQ).2 hS0

/-- Lemma 55: the denominator continuants are eventually nonzero. -/
theorem denominator_eventually_ne_zero (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ch03D (fun k : ℕ => q^k + q^(2*k)) n ≠ 0 := by
  have hlim := denominator_limit_series q hq hq1
  have hne := denominator_limit_ne_zero q hq hq1
  set L : ℂ := RNotes.qPochhammerInfinity (-(q^2)) (q^2) * S0 q with hLdef
  have hL : 0 < ‖L‖ := norm_pos_iff.mpr hne
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖ch03D (fun k : ℕ => q^k + q^(2*k)) n - L‖ < ‖L‖ / 2 := by
    have hball : ∀ᶠ y : ℂ in 𝓝 L, ‖y - L‖ < ‖L‖ / 2 := by
      refine Metric.eventually_nhds_iff.mpr ⟨‖L‖ / 2, half_pos hL, ?_⟩
      intro y hy
      simpa [dist_eq_norm] using hy
    exact hlim.eventually hball
  filter_upwards [hev] with n hn hzero
  rw [hzero, zero_sub, norm_neg] at hn
  linarith

/-- Lemma 56: total division respects limits when the denominator limit is nonzero. -/
theorem total_division_ratio_tendsto {N D : ℂ} {Nseq Dseq : ℕ → ℂ}
    (hN : Tendsto Nseq atTop (𝓝 N)) (hD : Tendsto Dseq atTop (𝓝 D)) (hDne : D ≠ 0) :
    Tendsto (fun n => Nseq n / Dseq n) atTop (𝓝 (N / D)) := by
  have hDinv : Tendsto (fun n => (Dseq n)⁻¹) atTop (𝓝 D⁻¹) :=
    (continuousAt_inv₀ hDne).tendsto.comp hD
  have hprod := hN.mul hDinv
  convert hprod using 1
  · ext n
    rw [div_eq_mul_inv]
  · rw [div_eq_mul_inv]

end
end RamanujanLostNotebook.PartI


