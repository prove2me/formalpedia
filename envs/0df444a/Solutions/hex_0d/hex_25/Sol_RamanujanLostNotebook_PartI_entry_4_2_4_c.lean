-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_4_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:39.497157+00:00
-- url     : https://prove2.me/submissions/7d1c8e3c-a1f4-46e3-9d3e-00b067832a1a

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_17.hex_89.Def_RNotes_P2M_PartI_entry_4_2_4_aux
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_f`

Title: Sign of u coefficients in residue 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.32).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

/- Analytic realization of the stabilized denominator products. -/
open RNotesQseries.Pending.JTPFormalPSPentagonal

/- Bilateral theta coefficients and the two exact five-sections. -/
/-! ## Five-sections at all residues -/

/- Exact connection to the platform polynomial: no convergence assumptions. -/
end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.Pending.JTPFormalPSPentagonal
end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_4_c`

Title: Five-section u coefficients, residue 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.4, p. 112, eq. (4.2.22).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-2 theta series, first summand. -/
lemma r4uE_29_46 (n : ℤ) : (r4uE 29 46 0 n : ℤ) = (75*n^2 - 17*n) / 2 := by
  have h := r4uE2 29 46 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-2 theta series, second summand. -/
lemma r4uE_4_71 (n : ℤ) : (r4uE 4 71 0 n : ℤ) = (75*n^2 - 67*n) / 2 := by
  have h := r4uE2 4 71 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_29_46 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-17) 0 q n = RNotes.ramanujanThetaTerm (-(q^29)) (-(q^46)) n := by
  have hA : -(q^29) = (-1 : ℂ) * q^29 := by ring
  have hB : -(q^46) = (-1 : ℂ) * q^46 := by ring
  have hexp : ((75*n^2 + (-17)*n + 0) / 2).toNat =
      29 * RNotes.thetaForwardExponent n + 46 * RNotes.thetaBackwardExponent n := by
    rw [show 29 * RNotes.thetaForwardExponent n + 46 * RNotes.thetaBackwardExponent n =
        r4uE 29 46 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-17)*n + 0) / 2 := by
      rw [show 75*n^2 + (-17)*n + 0 = 75*n^2 - 17*n by ring, ← r4uE_29_46 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-17)*n + 0 = 75*n^2 - 17*n by ring]
    exact (r4uE_29_46 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_4_71 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-67) 0 q n = RNotes.ramanujanThetaTerm (-(q^4)) (-(q^71)) n := by
  have hA : -(q^4) = (-1 : ℂ) * q^4 := by ring
  have hB : -(q^71) = (-1 : ℂ) * q^71 := by ring
  have hexp : ((75*n^2 + (-67)*n + 0) / 2).toNat =
      4 * RNotes.thetaForwardExponent n + 71 * RNotes.thetaBackwardExponent n := by
    rw [show 4 * RNotes.thetaForwardExponent n + 71 * RNotes.thetaBackwardExponent n =
        r4uE 4 71 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-67)*n + 0) / 2 := by
      rw [show 75*n^2 + (-67)*n + 0 = 75*n^2 - 67*n by ring, ← r4uE_4_71 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-67)*n + 0 = 75*n^2 - 67*n by ring]
    exact (r4uE_4_71 n).symm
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
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (-17) 0 q) ∧ Summable (ch04AlternatingTerm 75 (-67) 0 q) ∧
    HasSum (fun n : ℕ => (ch04U (5 * n + 2) : ℂ) * q ^ n)
      ((q ^ 0 * ((∑' n : ℤ, ch04AlternatingTerm 75 (-17) 0 q n) + q ^ 7 * (∑' n : ℤ, ch04AlternatingTerm 75 (-67) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq29 : ‖(-(q^29)) * (-(q^46))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖(-(q^4)) * (-(q^71))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs29 : Summable (ch04AlternatingTerm 75 (-17) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^29)) (-(q^46)) hq29).congr
      (fun n => (ch04AlternatingTerm_29_46 q n).symm)
  have hs4 : Summable (ch04AlternatingTerm 75 (-67) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^4)) (-(q^71)) hq4).congr
      (fun n => (ch04AlternatingTerm_4_71 q n).symm)
  have htheta29 : (∑' n : ℤ, ch04AlternatingTerm 75 (-17) 0 q n) =
      RNotes.ramanujanTheta (-(q^29)) (-(q^46)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-17) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^29)) (-(q^46)) n from
      tsum_congr (fun n => ch04AlternatingTerm_29_46 q n)]
    rfl
  have htheta4 : (∑' n : ℤ, ch04AlternatingTerm 75 (-67) 0 q n) =
      RNotes.ramanujanTheta (-(q^4)) (-(q^71)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-67) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^4)) (-(q^71)) n from
      tsum_congr (fun n => ch04AlternatingTerm_4_71 q n)]
    rfl
  have hG471 := r4u4_G_complement_eval 4 71 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hG4629 := r4u4_G_complement_eval 46 29 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hX7 := r4u4_Eval_Xpow_mul 7 hG471
  have hsum := r4u4_Eval_add hX7 hG4629
  rw [← r4uC_sectionR2] at hsum
  have hsum' : HasSum (fun n : ℕ => (ch04U (5*n+2) : ℂ) * q^n)
      (q^7 * (RNotes.ramanujanTheta (-(q^4)) (-(q^71)) / eulerF q) +
        (RNotes.ramanujanTheta (-(q^46)) (-(q^29)) / eulerF q)) := by
    refine hsum.congr_fun ?_
    intro n
    rw [r4u4_SectionR_coeff 2 n]
  refine ⟨heuler, hs29, hs4, ?_⟩
  rw [htheta29, htheta4]
  have hval : q^7 * (RNotes.ramanujanTheta (-(q^4)) (-(q^71)) / eulerF q) +
        (RNotes.ramanujanTheta (-(q^46)) (-(q^29)) / eulerF q) =
      (q^0 * (RNotes.ramanujanTheta (-(q^29)) (-(q^46)) +
        q^7 * RNotes.ramanujanTheta (-(q^4)) (-(q^71))) / eulerF q) := by
    rw [r4u4_ramanujanTheta_swap (-(q^46)) (-(q^29))]
    rw [pow_zero, one_mul]
    field_simp [heuler]
    ring
  rw [← hval]
  exact hsum'
