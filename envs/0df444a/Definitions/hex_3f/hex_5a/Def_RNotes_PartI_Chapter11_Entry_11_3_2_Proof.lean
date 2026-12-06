-- Prove2me | Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
-- name    : RNotes_PartI_Chapter11_Entry_11_3_2_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:21:16.91569+00:00
-- url     : https://prove2.me/theorems/3f5a0b0b-4ac8-5106-a281-dfbd25ec8b96
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_2_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_2_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_2_Proof of the rnote repository at 10f18208.

import Definitions.hex_6c.hex_8e.Def_RNotes_PartI_Chapter11_Entry_11_3_1
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.3.2: helper lemmas

Route: Entry 3.4.5's `transformedSeries_evaluation` (Entry 3.4.1 at the removable
diagonal `a = q`) evaluates the sum as `(q;q²)∞ ψ(-q³)/φ(-q)`; the rest is q-product
algebra and the identification of `phi` with `ramanujanTheta x x`.
-/

namespace RNotes.PartI.Chapter11.Entry_11_3_2_Proof

open RNotes
open RNotes.PartI.Chapter11.Entry_11_3_1 (qPochhammerInfinity_residue_three)

noncomputable section

set_option maxHeartbeats 1000000

theorem norm_pow_lt (t : ℂ) (ht : ‖t‖ < 1) (m : ℕ) (hm : m ≠ 0) : ‖t ^ m‖ < 1 :=
  Entry_11_3_1.norm_pow_lt_one_of_disk t ht m hm

theorem thetaExponent_add (n : ℤ) :
    thetaForwardExponent n + thetaBackwardExponent n = (n ^ 2).toNat := by
  unfold thetaForwardExponent thetaBackwardExponent
  have h1 : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
    have : Even (n * (n + 1)) := Int.even_mul_succ_self n
    have h2 : Even (n * (n - 1)) := Int.even_mul_pred_self n
    obtain ⟨a, ha⟩ := this
    obtain ⟨b, hb⟩ := h2
    have h3 : 2 * (a + b) = 2 * n ^ 2 := by nlinarith
    rw [ha, hb]
    generalize n ^ 2 = m at h3 ⊢
    omega
  have hnn1 : 0 ≤ n * (n + 1) / 2 := by
    apply Int.ediv_nonneg _ (by norm_num)
    nlinarith [sq_nonneg n, sq_nonneg (n + 1), sq_nonneg (2 * n + 1)]
  have hnn2 : 0 ≤ n * (n - 1) / 2 := by
    apply Int.ediv_nonneg _ (by norm_num)
    nlinarith [sq_nonneg n, sq_nonneg (n - 1), sq_nonneg (2 * n - 1)]
  omega

theorem phi_eq_theta (x : ℂ) : phi x = ramanujanTheta x x := by
  unfold phi ramanujanTheta
  apply tsum_congr
  intro n
  unfold ramanujanThetaTerm
  rw [← pow_add, thetaExponent_add]
  rw [← zpow_natCast, Int.toNat_of_nonneg (by positivity)]

theorem psiNeg3_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    PartII.Chapter03.Entry_3_4_5.psiNeg3 q =
      qPochhammerInfinity (q ^ 3) (q ^ 6) * qPochhammerInfinity (q ^ 12) (q ^ 12) := by
  have h12 : ‖q ^ 12‖ < 1 := norm_pow_lt q hq 12 (by norm_num)
  have h6 : ‖q ^ 6‖ < 1 := norm_pow_lt q hq 6 (by norm_num)
  have hab : (-q ^ 3) ^ 3 * (-q ^ 3) = q ^ 12 := by ring
  have ha : (-q ^ 3) ^ 3 ≠ 0 := pow_ne_zero 3 (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
  have hb : (-q ^ 3 : ℂ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hq0)
  have ht := ramanujanTheta_eq_thetaProduct ((-q ^ 3) ^ 3) (-q ^ 3) ha hb (by rw [hab]; exact h12)
  unfold PartII.Chapter03.Entry_3_4_5.psiNeg3
  rw [PartII.Chapter01.Entry_1_6_6.psi_eq_theta, ht]
  unfold ramanujanThetaProduct
  rw [hab, show -((-q ^ 3) ^ 3) = q ^ 9 by ring, show -(-q ^ 3) = q ^ 3 by ring]
  have h := qPochhammerInfinity_even_odd (q ^ 3) (q ^ 6) h6
  rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show q ^ 3 * q ^ 6 = q ^ 9 by ring] at h
  rw [h]
  ring

theorem entry02_pos (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    PartII.Chapter03.Entry_3_4_5.transformedSeries q = H6 (-q) / phi (-(q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt q hq 2 (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt q hq 3 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt q hq 4 (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt q hq 6 (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := norm_pow_lt q hq 12 (by norm_num)
  rw [PartII.Chapter03.Entry_3_4_5.transformedSeries_evaluation hq, psiNeg3_eq q hq hq0,
    phi_eq_theta]
  have hphi2 : PartII.Chapter01.Entry_1_4_9.phiNeg (q ^ 2) =
      ramanujanTheta (-(q ^ 2)) (-(q ^ 2)) := rfl
  rw [← hphi2]
  have hφ1 := PartII.Chapter01.Entry_1_4_9.phiNeg_mul_neg_product q hq
  have hφ2 := PartII.Chapter01.Entry_1_4_9.phiNeg_mul_neg_product (q ^ 2) hq2
  have hφ1ne := PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq
  have hφ2ne := PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2
  -- atoms
  have hNq : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq
  have hm : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q ^ 2)) (q ^ 2) (by simpa using hq2) hq2
  have hA := qPochhammerInfinity_even_odd q q hq
  rw [show q * q = q ^ 2 by ring] at hA
  have hB := qPochhammerInfinity_even_odd (-q) q hq
  rw [show -q * q = -(q ^ 2) by ring] at hB
  have hC := qPochhammerInfinity_residue_three (-q) (q ^ 2) hq2
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show -q * q ^ 2 = -(q ^ 3) by ring,
    show -q * (q ^ 2) ^ 2 = -(q ^ 5) by ring] at hC
  have hD := qPochhammerInfinity_mul_neg q (q ^ 2) hq2
  rw [show q ^ 2 = q ^ 2 from rfl] at hD
  have hD' : qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (-q) (q ^ 2) =
      qPochhammerInfinity (q ^ 2) (q ^ 4) := by
    rw [hD]; congr 1; ring
  have hE := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring] at hE
  have hG := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hG
  have hF := qPochhammerInfinity_mul_neg (q ^ 3) (q ^ 6) hq6
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring] at hF
  have hF2 := qPochhammerInfinity_even_odd (q ^ 6) (q ^ 6) hq6
  rw [show q ^ 6 * q ^ 6 = q ^ 12 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring] at hF2
  have hF' : qPochhammerInfinity (q ^ 3) (q ^ 6) * qPochhammerInfinity (-(q ^ 3)) (q ^ 6) =
      qPochhammerInfinity (q ^ 6) (q ^ 12) := hF
  unfold H6
  rw [show (-q) ^ 6 = q ^ 6 by ring, show (-q) ^ 5 = -(q ^ 5) by ring,
    mul_div_assoc', div_eq_div_iff hφ1ne hφ2ne]
  apply mul_right_cancel₀ (mul_ne_zero hNq hm)
  linear_combination
    (qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (q ^ 3) (q ^ 6) *
      qPochhammerInfinity (q ^ 12) (q ^ 12) * qPochhammerInfinity (-q) q) * hφ2
    + (qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (q ^ 3) (q ^ 6) *
      qPochhammerInfinity (q ^ 12) (q ^ 12) * qPochhammerInfinity (q ^ 2) (q ^ 2)) * hB
    + (qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (q ^ 3) (q ^ 6) *
      qPochhammerInfinity (q ^ 12) (q ^ 12) * qPochhammerInfinity (q ^ 2) (q ^ 2) *
      qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) * hC
    + (qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (q ^ 12) (q ^ 12) *
      qPochhammerInfinity (q ^ 2) (q ^ 2) * qPochhammerInfinity (-(q ^ 2)) (q ^ 2) *
      qPochhammerInfinity (-q) (q ^ 6) * qPochhammerInfinity (-(q ^ 5)) (q ^ 6)) * hF'
    - (qPochhammerInfinity (-q) (q ^ 6) * qPochhammerInfinity (-(q ^ 5)) (q ^ 6) *
      qPochhammerInfinity (q ^ 6) (q ^ 6) * qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) * hφ1
    - (qPochhammerInfinity (-q) (q ^ 6) * qPochhammerInfinity (-(q ^ 5)) (q ^ 6) *
      qPochhammerInfinity (-(q ^ 2)) (q ^ 2) * qPochhammerInfinity q q) * hF2
    - (qPochhammerInfinity (-q) (q ^ 6) * qPochhammerInfinity (-(q ^ 5)) (q ^ 6) *
      qPochhammerInfinity (q ^ 6) (q ^ 12) * qPochhammerInfinity (q ^ 12) (q ^ 12) *
      qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) * hA

theorem transformedSeries_zero :
    PartII.Chapter03.Entry_3_4_5.transformedSeries 0 = 1 := by
  rw [PartII.Chapter03.Entry_3_4_5.transformedSeries, tsum_eq_single 0]
  · simp [PartII.Chapter03.Entry_3_4_5.transformedTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [PartII.Chapter03.Entry_3_4_5.transformedTerm]

theorem entry02_all (q : ℂ) (hq : ‖q‖ < 1) :
    PartII.Chapter03.Entry_3_4_5.transformedSeries q = H6 (-q) / phi (-(q ^ 2)) := by
  by_cases hq0 : q = 0
  · subst q
    have h0 : ramanujanTheta (-(0 : ℂ) ^ 2) (-(0 : ℂ) ^ 2) = 1 := by
      have := ramanujanTheta_right_zero (0 : ℂ)
      simpa using this
    rw [transformedSeries_zero, phi_eq_theta, h0]
    simp [H6, qPochhammerInfinity, qPochhammerFactor]
  · exact entry02_pos q hq hq0

theorem sum_eq_transformedSeries (q : ℂ) :
    (∑' n : ℕ, poch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) / poch q q (2 * n + 1)) =
      PartII.Chapter03.Entry_3_4_5.transformedSeries q := by
  unfold PartII.Chapter03.Entry_3_4_5.transformedSeries
  apply tsum_congr
  intro n
  unfold PartII.Chapter03.Entry_3_4_5.transformedTerm
  rw [Entry_11_3_1.poch_eq_finiteQPoch, Entry_11_3_1.poch_eq_finiteQPoch,
    show n * (n + 1) = n ^ 2 + n by ring, mul_div_right_comm]

end

end RNotes.PartI.Chapter11.Entry_11_3_2_Proof


