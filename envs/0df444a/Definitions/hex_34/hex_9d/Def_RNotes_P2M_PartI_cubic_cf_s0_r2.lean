-- Prove2me | Definitions.hex_34.hex_9d.Def_RNotes_P2M_PartI_cubic_cf_s0_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s0_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:28:51.259276+00:00
-- url     : https://prove2.me/theorems/349d0d1b-5424-5003-b82f-f067af6ec80f
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s0
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s0` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s0 of the rnote repository at 702b352d.

import Definitions.hex_6e.hex_7e.Def_RNotes_P2M_PartI_cubic_cf_ccl_r2
import Definitions.hex_4c.hex_7a.Def_RNotes_P2M_PartI_cubic_cf_s1_r2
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

/-- Specialisation of `tL` at `a=1, b=-1, c=-q⁻¹`. -/
lemma tL_S0 (q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    tL q 1 (-1) (-q⁻¹) n =
      RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
        RNotesQseries.qPoch (q^4) (q^4) n := by
  rw [tL]
  have h1 : (1:ℂ) / (-q⁻¹) = -q := by field_simp
  have h2 : -(-q⁻¹) = q⁻¹ := by ring
  have h3 : (-1:ℂ) * (q^2) = -(q^2) := by ring
  rw [h1, h2, h3]
  have hpow : (q⁻¹)^n * q^(n*n+n) = q^(n*n) := by
    rw [inv_pow, ← div_eq_inv_mul]
    rw [div_eq_iff (pow_ne_zero n hq)]
    rw [mul_comm, ← pow_add]
  have hden : RNotesQseries.qPoch (q^2) (q^2) n * RNotesQseries.qPoch (-(q^2)) (q^2) n =
      RNotesQseries.qPoch (q^4) (q^4) n := qPoch_sq_mul_neg_sq q n
  rw [mul_assoc, hpow, hden]

/-- `1 + q^m ≠ 0` for `‖q‖ < 1`, all `m`. -/
lemma one_add_pow_ne_zero_all (q : ℂ) (hq1 : ‖q‖ < 1) (m : ℕ) :
    1 + q^m ≠ 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact one_add_pow_ne_zero q hq1 m (by omega)

/-- `(-1;q^2)_n / (-q^2;q^2)_n = 2/(1+q^{2n})`. -/
lemma qPoch_neg_one_div_neg_sq (q : ℂ) (n : ℕ) (hq1 : ‖q‖ < 1) :
    RNotesQseries.qPoch (-1) (q^2) n / RNotesQseries.qPoch (-(q^2)) (q^2) n =
      2 / (1 + q^(2*n)) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [RNotesQseries.qPoch_succ, RNotesQseries.qPoch_succ]
    have h1 : 1 - (-1) * (q^2)^m = 1 + q^(2*m) := by
      rw [show (-1) * (q^2)^m = -(q^(2*m)) by rw [← pow_mul]; ring]
      ring
    have h2 : 1 - (-(q^2)) * (q^2)^m = 1 + q^(2*m+2) := by
      rw [show (-(q^2)) * (q^2)^m = -(q^(2*m+2)) by rw [← pow_mul]; ring]
      ring
    rw [h1, h2]
    have hne1 : 1 + q^(2*m) ≠ 0 := one_add_pow_ne_zero_all q hq1 (2*m)
    have hne2 : 1 + q^(2*m+2) ≠ 0 := one_add_pow_ne_zero_all q hq1 (2*m+2)
    have hqne : RNotesQseries.qPoch (-(q^2)) (q^2) m ≠ 0 := by
      rw [qPoch_eq_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      rw [show 1 - (-(q^2)) * (q^2)^k = 1 + q^(2*(k+1)) by
        rw [show (-(q^2)) * (q^2)^k = -(q^(2*(k+1))) by rw [← pow_mul]; ring]
        ring]
      exact one_add_pow_ne_zero_all q hq1 (2*(k+1))
    have hstep : RNotesQseries.qPoch (-1) (q^2) m * (1 + q^(2*m)) /
        (RNotesQseries.qPoch (-(q^2)) (q^2) m * (1 + q^(2*m+2))) =
        (RNotesQseries.qPoch (-1) (q^2) m / RNotesQseries.qPoch (-(q^2)) (q^2) m) *
          ((1 + q^(2*m)) / (1 + q^(2*m+2))) :=
      mul_div_mul_comm _ _ _ _
    rw [hstep, ih, show 2 * (m + 1) = 2 * m + 2 by omega, div_mul_div_comm,
      mul_comm (2:ℂ) (1 + q^(2*m)), mul_div_mul_left (2:ℂ) (1 + q^(2*m+2)) hne1]

/-- Lemma 50: the finite `S_0` identity. -/
theorem finite_S0_identity (q : ℂ) (N : ℕ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑ n ∈ Finset.range (N+1), RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
      (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n))
    = RNotesQseries.qPoch (-q) (q^2) N *
      (1 / (RNotesQseries.qPochhammer (q^2) N)^2 +
        2 * ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
          (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1)))) := by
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
  have hcp : ∀ k : ℕ, 1 - (-q⁻¹) * (q^2)^(k+1) ≠ 0 := by
    intro k
    have hk : (-q⁻¹) * (q^2)^(k+1) = -q^(2*k+1) := by
      rw [← pow_mul, show 2*(k+1) = (2*k+1)+1 by ring, pow_succ', neg_mul,
        ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    rw [hk, sub_neg_eq_add]
    exact one_add_pow_ne_zero q hq1 (2*k+1) (by omega)
  have hap : ∀ k : ℕ, 1 - 1 * (q^2)^(k+1) ≠ 0 := fun k => by rw [one_mul]; exact hp k
  have hc : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq)
  have hmain := finite_CCL_master_identity_reg q 1 (-1) (-q⁻¹) N (by norm_num) hc
    hp hbp hcp hap
  have hcq : (-q⁻¹) * q^2 = -q := by
    rw [pow_two, neg_mul, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have h1 : (1:ℂ) / (-q⁻¹) = -q := by field_simp
  have h1' : (1:ℂ) / (-1) = -1 := by norm_num
  have hb2 : (-1:ℂ) * q^2 = -(q^2) := by ring
  have hL : LS q 1 (-1) (-q⁻¹) N =
      ∑ n ∈ Finset.range (N+1), RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n) := by
    rw [LS]
    apply Finset.sum_congr rfl
    intro n _
    rw [FL, tL_S0 q n hq]
    ring
  have h0 : FRr q 1 (-1) (-q⁻¹) N 0 =
      RNotesQseries.qPoch (-q) (q^2) N *
        (1 / (RNotesQseries.qPochhammer (q^2) N)^2) := by
    rw [FRr, if_pos (show (0:ℕ) = 0 from rfl), hcq, one_mul,
      ← qPochhammer_eq_qPoch (q^2) N]
    ring
  have hterm : ∀ m ∈ Finset.range N, FRr q 1 (-1) (-q⁻¹) N (m+1) =
      RNotesQseries.qPoch (-q) (q^2) N *
        (2 * ((-1:ℂ)^(m+1) * q^(3*(m+1)*(m+1)) /
          (RNotesQseries.qPochhammer (q^2) (N-(m+1)) *
            RNotesQseries.qPoch (q^2) (q^2) (N+(m+1))))) := by
    intro m _
    have hA : RNotesQseries.qPoch (-1) (q^2) (m+1) =
        2 * RNotesQseries.qPoch (-(q^2)) (q^2) m := by
      rw [qPoch_succ_front, show (-1:ℂ) * q^2 = -(q^2) by ring]; ring
    have hD1 : RNotesQseries.qPoch (q^2) (q^2) (m+1) =
        RNotesQseries.qPoch (q^2) (q^2) m * (1 - q^(2*(m+1))) := by
      rw [RNotesQseries.qPoch_succ]; ring
    have hD2 : RNotesQseries.qPoch (-(q^2)) (q^2) (m+1) =
        RNotesQseries.qPoch (-(q^2)) (q^2) m * (1 + q^(2*(m+1))) := by
      rw [RNotesQseries.qPoch_succ]; ring
    have hF : RNotesQseries.qPoch (q^2) (q^2) (N+(m+1)) =
        RNotesQseries.qPoch (q^2) (q^2) m *
          RNotesQseries.qPoch ((q^2)^(m+1)) (q^2) (N+1) := by
      rw [show N + (m+1) = m + (N+1) by ring, qPoch_add (q^2) (q^2) m (N+1), ← pow_succ']
    have hsq : (1:ℂ) - 1 * (q^2)^(2*(m+1)) = (1 - q^(2*(m+1))) * (1 + q^(2*(m+1))) := by ring
    have hE1 : RNotesQseries.qPoch (1 * (q^2)^(m+1)) (q^2) (N+1) =
        RNotesQseries.qPoch ((q^2)^(m+1)) (q^2) (N+1) := by rw [one_mul]
    have hX : (-(-1:ℂ) * -q⁻¹)^(m+1) = (-1)^(m+1) * (q^(m+1))⁻¹ := by
      rw [show -(-1:ℂ) * -q⁻¹ = -q⁻¹ by ring, neg_pow (q⁻¹) (m+1), inv_pow q (m+1)]
    have hPq := qPoch_pp_ne_zero q hp m
    have hPm : RNotesQseries.qPoch (-(q^2)) (q^2) m ≠ 0 := by
      have h := qPoch_bp_ne_zero q (-1) hbp m; rwa [hb2] at h
    have hDq : RNotesQseries.qPoch (-q) (q^2) (m+1) ≠ 0 := by
      have h := qPoch_cp_ne_zero q (-q⁻¹) hcp (m+1); rwa [hcq] at h
    have hQ1 : 1 - q^(2*(m+1)) ≠ 0 := one_sub_pow_ne_zero q hq1 _ (by omega)
    have hQ2 : 1 + q^(2*(m+1)) ≠ 0 := one_add_pow_ne_zero q hq1 _ (by omega)
    have hPh := qPochhammer_ne_zero q hp (N-(m+1))
    have hE : RNotesQseries.qPoch ((q^2)^(m+1)) (q^2) (N+1) ≠ 0 := by
      have h := qPoch_apow_ne_zero q 1 hap (m+1) (by omega) (N+1); rwa [one_mul] at h
    have hqm : q^(m+1) ≠ 0 := pow_ne_zero _ hq
    rw [FRr, if_neg (show m + 1 ≠ 0 by omega), aR, hcq, h1, h1', hb2, hX, hA,
      hD1, hD2, hsq, hE1, hF]
    field_simp
    ring
  have hR : RSr q 1 (-1) (-q⁻¹) N =
      RNotesQseries.qPoch (-q) (q^2) N *
        (1 / (RNotesQseries.qPochhammer (q^2) N)^2 +
          2 * ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
            (RNotesQseries.qPochhammer (q^2) (N-(n+1)) *
              RNotesQseries.qPoch (q^2) (q^2) (N+(n+1)))) := by
    rw [RSr, Finset.sum_range_succ', h0, Finset.sum_congr rfl hterm, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    ring
  rw [hL, hR] at hmain
  exact hmain

end
end RamanujanLostNotebook.PartI


