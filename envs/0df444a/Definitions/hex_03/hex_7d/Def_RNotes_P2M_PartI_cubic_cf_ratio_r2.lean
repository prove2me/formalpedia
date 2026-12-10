-- Prove2me | Definitions.hex_03.hex_7d.Def_RNotes_P2M_PartI_cubic_cf_ratio_r2
-- name    : RNotes_P2M_PartI_cubic_cf_ratio_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:34:11.111598+00:00
-- url     : https://prove2.me/theorems/037de77d-c6ae-5427-a6fe-3671195c5c86
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_ratio
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_ratio` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_ratio of the rnote repository at 702b352d.

import Definitions.hex_dd.hex_95.Def_RNotes_P2M_PartI_cubic_cf_denom_r2
import Definitions.hex_35.hex_86.Def_RNotes_P2M_PartI_cubic_cf_s0_prod_r2
import Definitions.hex_99.hex_08.Def_RNotes_P2M_PartI_cubic_cf_s1_prod_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 2000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- Splitting a product over `range (3*N)` into three residue classes mod 3. -/
lemma prod_range_three_mul (f : ℕ → ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range (3*N), f n) =
      (∏ k ∈ Finset.range N, f (3*k)) * (∏ k ∈ Finset.range N, f (3*k+1)) *
        (∏ k ∈ Finset.range N, f (3*k+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 3 by ring]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    rw [ih]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

/-- `(q;q^2)_∞ = (q;q^6)_∞ (q^3;q^6)_∞ (q^5;q^6)_∞`. -/
theorem qPochhammerInfinity_q_sq_eq_mod_three (q : ℂ) (hq1 : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity q (q^2) =
      RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^3) (q^6) *
        RNotes.qPochhammerInfinity (q^5) (q^6) := by
  have hQ2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hQ6 : ‖q^6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hL : Tendsto (fun M : ℕ => RNotesQseries.qPoch q (q^2) (6*M)) atTop
      (𝓝 (RNotes.qPochhammerInfinity q (q^2))) := by
    have h := RNotes.tendsto_finiteQPoch_atTop q (q^2) hQ2
    exact h.comp (tendsto_atTop_atTop.mpr fun b => ⟨2*b, fun M hM => by omega⟩)
  have hR : Tendsto (fun M : ℕ =>
      RNotesQseries.qPoch q (q^6) (2*M) * RNotesQseries.qPoch (q^3) (q^6) (2*M) *
        RNotesQseries.qPoch (q^5) (q^6) (2*M)) atTop
      (𝓝 (RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^3) (q^6) *
        RNotes.qPochhammerInfinity (q^5) (q^6))) := by
    have h1 : Tendsto (fun M : ℕ => RNotesQseries.qPoch q (q^6) (2*M)) atTop
        (𝓝 (RNotes.qPochhammerInfinity q (q^6))) :=
      (RNotes.tendsto_finiteQPoch_atTop q (q^6) hQ6).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by omega⟩)
    have h2 : Tendsto (fun M : ℕ => RNotesQseries.qPoch (q^3) (q^6) (2*M)) atTop
        (𝓝 (RNotes.qPochhammerInfinity (q^3) (q^6))) :=
      (RNotes.tendsto_finiteQPoch_atTop (q^3) (q^6) hQ6).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by omega⟩)
    have h3 : Tendsto (fun M : ℕ => RNotesQseries.qPoch (q^5) (q^6) (2*M)) atTop
        (𝓝 (RNotes.qPochhammerInfinity (q^5) (q^6))) :=
      (RNotes.tendsto_finiteQPoch_atTop (q^5) (q^6) hQ6).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by omega⟩)
    exact (h1.mul h2).mul h3
  have heq : ∀ M : ℕ, RNotesQseries.qPoch q (q^2) (6*M) =
      RNotesQseries.qPoch q (q^6) (2*M) * RNotesQseries.qPoch (q^3) (q^6) (2*M) *
        RNotesQseries.qPoch (q^5) (q^6) (2*M) := by
    intro M
    have hsplit := prod_range_three_mul (fun n : ℕ => 1 - q * (q^2)^n) (2*M)
    rw [show 3 * (2*M) = 6*M by ring] at hsplit
    rw [qPoch_eq_prod, qPoch_eq_prod,
      qPoch_eq_prod, qPoch_eq_prod]
    rw [hsplit]
    have hq2 : ∀ k : ℕ, (q^2)^(3*k) = (q^6)^k := by
      intro k
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have hq21 : ∀ k : ℕ, (q^2)^(3*k+1) = q^2 * (q^6)^k := by
      intro k
      rw [pow_succ, hq2]
      ring
    have hq22 : ∀ k : ℕ, (q^2)^(3*k+2) = q^4 * (q^6)^k := by
      intro k
      rw [pow_succ, pow_succ, hq2]
      ring
    have h1 : (∏ k ∈ Finset.range (2*M), (1 - q * (q^2)^(3*k))) =
        ∏ j ∈ Finset.range (2*M), (1 - q * (q^6)^j) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [hq2]
    have h2 : (∏ k ∈ Finset.range (2*M), (1 - q * (q^2)^(3*k+1))) =
        ∏ j ∈ Finset.range (2*M), (1 - q^3 * (q^6)^j) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [hq21]
      ring
    have h3 : (∏ k ∈ Finset.range (2*M), (1 - q * (q^2)^(3*k+2))) =
        ∏ j ∈ Finset.range (2*M), (1 - q^5 * (q^6)^j) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [hq22]
      ring
    rw [h1, h2, h3]
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall fun M => heq M)) hR

/-- Lemma 57: `S_1(q)/S_0(q) = (q;q^2)_∞ / (q^3;q^6)_∞^3`. -/
theorem S1_div_S0_simplify (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    S1 q / S0 q = RNotes.qPochhammerInfinity q (q^2) /
      (RNotes.qPochhammerInfinity (q^3) (q^6))^3 := by
  have hQ : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hQ6 : ‖q^6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hR : RNotes.qPochhammerInfinity (-q) (q^2) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ
    · intro n
      rw [RNotes.qPochhammerFactor]
      have h : (-q) * (q^2)^n = -q^(2*n+1) := by
        rw [show (q^2)^n = q^(2*n) by rw [← pow_mul]]
        rw [neg_mul, ← pow_succ']
      rw [h, sub_neg_eq_add]
      exact one_add_pow_ne_zero_all q hq1 (2*n+1)
  have hP : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 := (qPoch_inf_ne_zero (q^2) hQ).1
  have hC : RNotes.qPochhammerInfinity (q^6) (q^6) ≠ 0 := (qPoch_inf_ne_zero (q^6) hQ6).1
  have hD : RNotes.qPochhammerInfinity (q^3) (q^6) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ6
    · intro n
      rw [RNotes.qPochhammerFactor]
      have h : q^3 * (q^6)^n = q^(6*n+3) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      rw [h]
      exact one_sub_pow_ne_zero q hq1 (6*n+3) (by omega)
  have hA : RNotes.qPochhammerInfinity q (q^6) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ6
    · intro n
      rw [RNotes.qPochhammerFactor]
      have h : q * (q^6)^n = q^(6*n+1) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_succ']
      rw [h]
      exact one_sub_pow_ne_zero q hq1 (6*n+1) (by omega)
  have hB : RNotes.qPochhammerInfinity (q^5) (q^6) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ6
    · intro n
      rw [RNotes.qPochhammerFactor]
      have h : q^5 * (q^6)^n = q^(6*n+5) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      rw [h]
      exact one_sub_pow_ne_zero q hq1 (6*n+5) (by omega)
  have h1 : S1 q / S0 q =
      (RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^5) (q^6)) /
        (RNotes.qPochhammerInfinity (q^3) (q^6))^2 := by
    rw [S1_product q hq hq1, S0_product q hq hq1]
    field_simp [hR, hP, hC, hD]
  have h2 := qPochhammerInfinity_q_sq_eq_mod_three q hq1
  rw [h1, h2]
  field_simp [hD]

end
end RamanujanLostNotebook.PartI


