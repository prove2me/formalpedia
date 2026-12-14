-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_4_e
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:19:10.538191+00:00
-- url     : https://prove2.me/submissions/dc610400-ec08-4d98-bc50-bebd49ffaa6a

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Theorems.hex_b2.hex_9c.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_f
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_17.hex_89.Def_RNotes_P2M_PartI_entry_4_2_4_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_4_e`

Title: Five-section u coefficients, residue 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.4, p. 112, eq. (4.2.24).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-4 theta series, first summand. -/
lemma r4uE_26_49 (n : ℤ) : (r4uE 26 49 0 n : ℤ) = (75*n^2 - 23*n) / 2 := by
  have h := r4uE2 26 49 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-4 theta series, second summand. -/
lemma r4uE_1_74 (n : ℤ) : (r4uE 1 74 0 n : ℤ) = (75*n^2 - 73*n) / 2 := by
  have h := r4uE2 1 74 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_26_49 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-23) 0 q n = RNotes.ramanujanThetaTerm (-(q^26)) (-(q^49)) n := by
  have hA : -(q^26) = (-1 : ℂ) * q^26 := by ring
  have hB : -(q^49) = (-1 : ℂ) * q^49 := by ring
  have hexp : ((75*n^2 + (-23)*n + 0) / 2).toNat =
      26 * RNotes.thetaForwardExponent n + 49 * RNotes.thetaBackwardExponent n := by
    rw [show 26 * RNotes.thetaForwardExponent n + 49 * RNotes.thetaBackwardExponent n =
        r4uE 26 49 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-23)*n + 0) / 2 := by
      rw [show 75*n^2 + (-23)*n + 0 = 75*n^2 - 23*n by ring, ← r4uE_26_49 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-23)*n + 0 = 75*n^2 - 23*n by ring]
    exact (r4uE_26_49 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_1_74 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-73) 0 q n = RNotes.ramanujanThetaTerm (-(q^1)) (-(q^74)) n := by
  have hA : -(q^1) = (-1 : ℂ) * q^1 := by ring
  have hB : -(q^74) = (-1 : ℂ) * q^74 := by ring
  have hexp : ((75*n^2 + (-73)*n + 0) / 2).toNat =
      1 * RNotes.thetaForwardExponent n + 74 * RNotes.thetaBackwardExponent n := by
    rw [show 1 * RNotes.thetaForwardExponent n + 74 * RNotes.thetaBackwardExponent n =
        r4uE 1 74 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-73)*n + 0) / 2 := by
      rw [show 75*n^2 + (-73)*n + 0 = 75*n^2 - 73*n by ring, ← r4uE_1_74 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-73)*n + 0 = 75*n^2 - 73*n by ring]
    exact (r4uE_1_74 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (-23) 0 q) ∧ Summable (ch04AlternatingTerm 75 (-73) 0 q) ∧
    HasSum (fun n : ℕ => (ch04U (5 * n + 4) : ℂ) * q ^ n)
      (-(q ^ 0 * ((∑' n : ℤ, ch04AlternatingTerm 75 (-23) 0 q n) + q ^ 8 * (∑' n : ℤ, ch04AlternatingTerm 75 (-73) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq26 : ‖(-(q^26)) * (-(q^49))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq1 : ‖(-(q^1)) * (-(q^74))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs26 : Summable (ch04AlternatingTerm 75 (-23) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^26)) (-(q^49)) hq26).congr
      (fun n => (ch04AlternatingTerm_26_49 q n).symm)
  have hs1 : Summable (ch04AlternatingTerm 75 (-73) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^1)) (-(q^74)) hq1).congr
      (fun n => (ch04AlternatingTerm_1_74 q n).symm)
  have htheta26 : (∑' n : ℤ, ch04AlternatingTerm 75 (-23) 0 q n) =
      RNotes.ramanujanTheta (-(q^26)) (-(q^49)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-23) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^26)) (-(q^49)) n from
      tsum_congr (fun n => ch04AlternatingTerm_26_49 q n)]
    rfl
  have htheta1 : (∑' n : ℤ, ch04AlternatingTerm 75 (-73) 0 q n) =
      RNotes.ramanujanTheta (-(q^1)) (-(q^74)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-73) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^1)) (-(q^74)) n from
      tsum_congr (fun n => ch04AlternatingTerm_1_74 q n)]
    rfl
  have hG4926 := r4u4_G_complement_eval 49 26 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hG174 := r4u4_G_complement_eval 1 74 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hX8 := r4u4_Eval_X8_mul hG174
  have hsum := r4uEval_sub (r4u4_Eval_neg hG4926) hX8
  rw [← r4uC_sectionR4] at hsum
  have hsum' : HasSum (fun n : ℕ => (ch04U (5*n+4) : ℂ) * q^n)
      (-(RNotes.ramanujanTheta (-(q^49)) (-(q^26)) / eulerF q) -
        q^8 * (RNotes.ramanujanTheta (-(q^1)) (-(q^74)) / eulerF q)) := by
    refine hsum.congr_fun ?_
    intro n
    rw [r4u4_SectionR_coeff 4 n]
  refine ⟨heuler, hs26, hs1, ?_⟩
  rw [htheta26, htheta1]
  have hval : -(RNotes.ramanujanTheta (-(q^49)) (-(q^26)) / eulerF q) -
        q^8 * (RNotes.ramanujanTheta (-(q^1)) (-(q^74)) / eulerF q) =
      -(q^0 * (RNotes.ramanujanTheta (-(q^26)) (-(q^49)) +
        q^8 * RNotes.ramanujanTheta (-(q^1)) (-(q^74))) / eulerF q) := by
    rw [r4u4_ramanujanTheta_swap (-(q^49)) (-(q^26))]
    field_simp [heuler]
    ring
  rw [← hval]
  exact hsum'
