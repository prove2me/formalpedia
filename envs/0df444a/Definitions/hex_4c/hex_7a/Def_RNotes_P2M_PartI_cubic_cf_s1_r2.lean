-- Prove2me | Definitions.hex_4c.hex_7a.Def_RNotes_P2M_PartI_cubic_cf_s1_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s1_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:27:55.276612+00:00
-- url     : https://prove2.me/theorems/4c7a48c0-3875-56a6-8e1a-6fa66fa68734
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s1
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s1 of the rnote repository at 702b352d.

import Definitions.hex_6e.hex_7e.Def_RNotes_P2M_PartI_cubic_cf_ccl_r2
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

/-- `(-q;q^2)_n * (1 + q^(2n+1)) = (1+q) * (-q^3;q^2)_n`. -/
lemma qPoch_neg_ratio (q : ℂ) (n : ℕ) :
    RNotesQseries.qPoch (-q) (q^2) n * (1 + q^(2*n+1)) =
      (1+q) * RNotesQseries.qPoch (-q^3) (q^2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 - -q * (q^2)^n = 1 + q^(2*n+1) := by
      have : -q * (q^2)^n = -(q^(2*n+1)) := by
        rw [← pow_mul]; congr 1; ring
      rw [this]; ring
    have h2 : 1 - -q^3 * (q^2)^n = 1 + q^(2*n+3) := by
      have : -q^3 * (q^2)^n = -(q^(2*n+3)) := by
        rw [← pow_mul]; congr 1; ring
      rw [this]; ring
    have h3 : 2*(n+1)+1 = 2*n+3 := by ring
    rw [RNotesQseries.qPoch_succ, RNotesQseries.qPoch_succ, h1, h2, h3, ih]
    ring

/-- `(q^2;q^2)_n * (-q^2;q^2)_n = (q^4;q^4)_n`. -/
lemma qPoch_sq_mul_neg_sq (q : ℂ) (n : ℕ) :
    RNotesQseries.qPoch (q^2) (q^2) n * RNotesQseries.qPoch (-(q^2)) (q^2) n =
      RNotesQseries.qPoch (q^4) (q^4) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RNotesQseries.qPoch_succ, RNotesQseries.qPoch_succ,
      RNotesQseries.qPoch_succ]
    have h1 : 1 - q^2 * (q^2)^n = 1 - (q^2)^(n+1) := by
      rw [show (q^2)^(n+1) = q^2 * (q^2)^n from pow_succ' (q^2) n]
    have h2 : 1 - -(q^2) * (q^2)^n = 1 + (q^2)^(n+1) := by
      rw [show (q^2)^(n+1) = q^2 * (q^2)^n from pow_succ' (q^2) n]; ring
    have h3 : 1 - q^4 * (q^4)^n = 1 - (q^4)^(n+1) := by
      rw [show (q^4)^(n+1) = q^4 * (q^4)^n from pow_succ' (q^4) n]
    rw [h1, h2, h3]
    set x := (q^2)^(n+1) with hx
    have h4 : x^2 = (q^4)^(n+1) := by
      rw [hx]
      rw [show ((q^2)^(n+1))^2 = (q^2)^((n+1)*2) by rw [← pow_mul]]
      rw [show (q^4)^(n+1) = (q^2)^(2*(n+1)) by
        rw [show q^4 = (q^2)^2 by ring, ← pow_mul]]
      congr 1
      ring
    rw [← h4, ← ih]
    ring

/-- The `n`-th summand of the LHS of Lemma 44, in terms of `FL`. -/
lemma S1_term_L (q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    FL q (q^2) (-1) (-q) N n =
      RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n) := by
  rw [FL, tL]
  have hdiv : q^2 / (-q) = -q := by field_simp
  rw [hdiv]
  have hden : RNotesQseries.qPoch (q^2) (q^2) n * RNotesQseries.qPoch ((-1)*(q^2)) (q^2) n =
      RNotesQseries.qPoch (q^4) (q^4) n := by
    rw [show (-1)*(q^2) = -(q^2) by ring]
    exact qPoch_sq_mul_neg_sq q n
  rw [hden]
  rw [show - -q = q by ring]
  have hqpow : q^n * q^(n*n+n) = q^(n*n+2*n) := by
    rw [← pow_add]
    congr 1
    ring
  rw [show RNotesQseries.qPoch (-q) (q^2) n * q^n * q^(n*n+n) =
      RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) by rw [mul_assoc, hqpow]]
  ring

/-- The specialised `aH` summand. -/
lemma aH_spec (q : ℂ) (n : ℕ) (hq : q ≠ 0)
    (h1 : RNotesQseries.qPoch (q^2) (q^2) n ≠ 0)
    (h2 : RNotesQseries.qPoch (-(q^2)) (q^2) n ≠ 0) :
    aH q (q^2) (-1) (-q) n =
      RNotesQseries.qPoch (-q) (q^2) n * (-q)^n * q^(3*n*n+n) /
        RNotesQseries.qPoch (-q^3) (q^2) n := by
  rw [aH, aR]
  have hdiv1 : q^2 / (-1) = -q^2 := by ring
  have hdiv2 : q^2 / (-q) = -q := by field_simp
  have hbc : -(-1) * (-q) = -q := by ring
  rw [hdiv1, hdiv2, hbc]
  rw [show (-1)*(q^2) = -(q^2) by ring, show (-q)*(q^2) = -(q^3) by ring]
  field_simp [h1, h2]

/-- The `n`-th summand of the RHS of Lemma 44, in terms of `FR`. -/
lemma S1_term_R (q : ℂ) (N n : ℕ) (hq : q ≠ 0)
    (h1 : RNotesQseries.qPoch (q^2) (q^2) n ≠ 0)
    (h2 : RNotesQseries.qPoch (-(q^2)) (q^2) n ≠ 0)
    (h3 : RNotesQseries.qPoch (-(q^3)) (q^2) n ≠ 0)
    (h4 : 1 + q^(2*n+1) ≠ 0)
    (hD : RNotesQseries.qPochhammer (q^2) (N-n) ≠ 0)
    (hE : RNotesQseries.qPoch (q^2) (q^2) (N+n+1) ≠ 0) :
    FR q (q^2) (-1) (-q) N n =
      (1+q) * RNotesQseries.qPoch (-q^3) (q^2) N * (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n+1)) := by
  rw [FR]
  have harg : (-q)*(q^2) = -q^3 := by ring
  have hpow : q^2 * (q^2)^(2*n) = q^(4*n+2) := by
    rw [← pow_mul, ← pow_add, show 2 + 2*(2*n) = 4*n+2 by ring]
  rw [harg, hpow, aH_spec q n hq h1 h2]
  have hneg : (-q)^n * q^(3*n*n+n) = (-1)^n * q^(3*n*n+2*n) := by
    rw [neg_pow, mul_assoc, ← pow_add, show n + (3*n*n+n) = 3*n*n+2*n by ring]
  have hx : 1 - q^(4*n+2) = (1 - q^(2*n+1)) * (1 + q^(2*n+1)) := by
    rw [show 4*n+2 = 2*(2*n+1) by ring, pow_mul']
    ring
  have hratio := qPoch_neg_ratio q n
  congr 1
  rw [hx, mul_div_assoc', div_eq_iff h3]
  linear_combination
    (RNotesQseries.qPoch (-q^3) (q^2) N * (1 - q^(2*n+1)) * (1 + q^(2*n+1)) *
        RNotesQseries.qPoch (-q) (q^2) n) * hneg +
    (RNotesQseries.qPoch (-q^3) (q^2) N * (1 - q^(2*n+1)) *
        ((-1)^n * q^(3*n*n+2*n))) * hratio

/-- `1 - q^m ≠ 0` for `0 < m` and `‖q‖ < 1`. -/
lemma one_sub_pow_ne_zero (q : ℂ) (hq1 : ‖q‖ < 1) (m : ℕ) (hm : 0 < m) :
    1 - q^m ≠ 0 := by
  intro h
  have h1 : ‖q^m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have h2 : q^m = 1 := (sub_eq_zero.mp h).symm
  rw [h2, norm_one] at h1
  exact lt_irrefl 1 h1

/-- `1 + q^m ≠ 0` for `0 < m` and `‖q‖ < 1`. -/
lemma one_add_pow_ne_zero (q : ℂ) (hq1 : ‖q‖ < 1) (m : ℕ) (hm : 0 < m) :
    1 + q^m ≠ 0 := by
  intro h
  have h1 : ‖q^m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have h2 : q^m = -1 := by
    have := eq_neg_of_add_eq_zero_right h
    simpa using this
  rw [h2, norm_neg, norm_one] at h1
  exact lt_irrefl 1 h1

/-- Lemma 44: the finite `S_1` identity. -/
theorem finite_S1_identity (q : ℂ) (N : ℕ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑ n ∈ Finset.range (N+1), RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
      (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n))
    = (1+q) * RNotesQseries.qPoch (-q^3) (q^2) N *
      (∑ n ∈ Finset.range (N+1), (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n+1))) := by
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0 := by
    intro k
    have h := one_sub_pow_ne_zero q hq1 (2*(k+1)) (by omega)
    rwa [show 1 - q^(2*(k+1)) = 1 - (q^2)^(k+1) by
      rw [show (q^2)^(k+1) = q^(2*(k+1)) by rw [← pow_mul]]] at h
  have hbp : ∀ k : ℕ, 1 - (-1) * (q^2)^(k+1) ≠ 0 := by
    intro k
    have h := one_add_pow_ne_zero q hq1 (2*(k+1)) (by omega)
    rwa [show 1 + q^(2*(k+1)) = 1 - (-1) * (q^2)^(k+1) by
      rw [show (q^2)^(k+1) = q^(2*(k+1)) by rw [← pow_mul]]; ring] at h
  have hcp : ∀ k : ℕ, 1 - (-q) * (q^2)^(k+1) ≠ 0 := by
    intro k
    have h := one_add_pow_ne_zero q hq1 (2*k+3) (by omega)
    rwa [show 1 + q^(2*k+3) = 1 - (-q) * (q^2)^(k+1) by
      rw [show (q^2)^(k+1) = q^(2*(k+1)) by rw [← pow_mul]]; ring] at h
  have hap : ∀ k : ℕ, 1 - q^2 * (q^2)^(k+1) ≠ 0 := by
    intro k
    have h := one_sub_pow_ne_zero q hq1 (2*k+4) (by omega)
    rwa [show 1 - q^(2*k+4) = 1 - q^2 * (q^2)^(k+1) by
      rw [show (q^2)^(k+1) = q^(2*(k+1)) by rw [← pow_mul]]; ring] at h
  have ha1 : 1 - q^2 ≠ 0 := one_sub_pow_ne_zero q hq1 2 (by omega)
  have hmain := finite_CCL_master_identity q (q^2) (-1) (-q) N (by norm_num) (by simpa using hq)
    hp hbp hcp hap ha1
  have hL : LS q (q^2) (-1) (-q) N =
      ∑ n ∈ Finset.range (N+1), RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n) := by
    rw [LS]
    apply Finset.sum_congr rfl
    intro n hn
    exact S1_term_L q N n hq
  have hR : RS q (q^2) (-1) (-q) N =
      (1+q) * RNotesQseries.qPoch (-q^3) (q^2) N *
        (∑ n ∈ Finset.range (N+1), (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
          (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n+1))) := by
    rw [RS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have h1 : RNotesQseries.qPoch (q^2) (q^2) n ≠ 0 := qPoch_pp_ne_zero q hp n
    have h2 : RNotesQseries.qPoch (-(q^2)) (q^2) n ≠ 0 := by
      have h := qPoch_bp_ne_zero q (-1) hbp n
      rwa [show (-1)*(q^2) = -(q^2) by ring] at h
    have h3 : RNotesQseries.qPoch (-(q^3)) (q^2) n ≠ 0 := by
      have h := qPoch_cp_ne_zero q (-q) hcp n
      rwa [show (-q)*(q^2) = -(q^3) by ring] at h
    have h4 : 1 + q^(2*n+1) ≠ 0 := one_add_pow_ne_zero q hq1 (2*n+1) (by omega)
    have hD : RNotesQseries.qPochhammer (q^2) (N-n) ≠ 0 := qPochhammer_ne_zero q hp (N-n)
    have hE : RNotesQseries.qPoch (q^2) (q^2) (N+n+1) ≠ 0 := qPoch_pp_ne_zero q hp (N+n+1)
    rw [S1_term_R q N n hq h1 h2 h3 h4 hD hE]
    ring
  rw [hL, hR] at hmain
  exact hmain

end
end RamanujanLostNotebook.PartI


