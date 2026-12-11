-- Prove2me | Definitions.hex_a1.hex_f7.Def_RNotes_P2M_PartI_entry_4_2_2_e
-- name    : RNotes_P2M_PartI_entry_4_2_2_e
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T14:53:57.861343+00:00
-- url     : https://prove2.me/theorems/a1f7d6c1-d4bf-5e38-a430-005779673677
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_2_2_e
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_2_2_e` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_2_2_e of the rnote repository at latest.

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_0b.hex_32.Def_RNotes_P2M_PartI_corollary_4_2_1_h
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_2_e`

Title: Five-section v coefficients, residue 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.2, p. 109, eq. (4.2.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-4 theta series. -/
lemma r4E_58_17 (n : ℤ) : (r4hE 58 17 0 n : ℤ) = (75*n^2 + 41*n) / 2 := by
  have h := r4hE2 58 17 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-4 theta series, second summand. -/
lemma r4E_67_8 (n : ℤ) : (r4hE 67 8 0 n : ℤ) = (75*n^2 + 59*n) / 2 := by
  have h := r4hE2 67 8 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_58_17 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 41 0 q n = RNotes.ramanujanThetaTerm (-(q^58)) (-(q^17)) n := by
  have hA : -(q^58) = (-1 : ℂ) * q^58 := by ring
  have hB : -(q^17) = (-1 : ℂ) * q^17 := by ring
  have hexp : ((75*n^2 + 41*n + 0) / 2).toNat =
      58 * RNotes.thetaForwardExponent n + 17 * RNotes.thetaBackwardExponent n := by
    rw [show 58 * RNotes.thetaForwardExponent n + 17 * RNotes.thetaBackwardExponent n =
        r4hE 58 17 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 41*n + 0) / 2 := by
      rw [show 75*n^2 + 41*n + 0 = 75*n^2 + 41*n by ring, ← r4E_58_17 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 41*n + 0 = 75*n^2 + 41*n by ring]
    exact (r4E_58_17 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_67_8 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 59 0 q n = RNotes.ramanujanThetaTerm (-(q^67)) (-(q^8)) n := by
  have hA : -(q^67) = (-1 : ℂ) * q^67 := by ring
  have hB : -(q^8) = (-1 : ℂ) * q^8 := by ring
  have hexp : ((75*n^2 + 59*n + 0) / 2).toNat =
      67 * RNotes.thetaForwardExponent n + 8 * RNotes.thetaBackwardExponent n := by
    rw [show 67 * RNotes.thetaForwardExponent n + 8 * RNotes.thetaBackwardExponent n =
        r4hE 67 8 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 59*n + 0) / 2 := by
      rw [show 75*n^2 + 59*n + 0 = 75*n^2 + 59*n by ring, ← r4E_67_8 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 59*n + 0 = 75*n^2 + 59*n by ring]
    exact (r4E_67_8 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Swapping the two theta parameters. -/
lemma ramanujanTheta_swap (a b : ℂ) :
    RNotes.ramanujanTheta a b = RNotes.ramanujanTheta b a := by
  unfold RNotes.ramanujanTheta
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => RNotes.ramanujanThetaTerm a b n)]
  exact tsum_congr (fun n => RNotes.ramanujanThetaTerm_swap_neg a b n)

private theorem r4Eval_neg_e {p : PowerSeries ℂ} {q z : ℂ}
    (h : r4hEval p q z) : r4hEval (-p) q (-z) := by
  unfold r4hEval at h ⊢
  simpa [neg_mul] using h.neg

private theorem r4P_all_eq_eulerPS_e :
    r4hP ℂ (fun _ => True) = qPochInfPS ℂ := by
  apply r4hEval_unique _ _ (fun q => RNotes.eulerFunction q)
  · intro q hq
    simpa only [r4hA_all] using r4hP_eval (fun _ => True) q hq
  · intro q hq
    have h :=
      RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_qPochInfPS q
        (by linarith : ‖q‖ < 1)
    rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
    simpa only [r4hEval, RNotes.eulerFunction] using h

private theorem r4G_all_eq_partition_e :
    r4hG ℂ (fun _ => True) = partitionGenFun ℂ := by
  have hG : qPochInfPS ℂ * r4hG ℂ (fun _ => True) = 1 := by
    simpa only [r4P_all_eq_eulerPS_e] using r4hPG ℂ (fun _ => True)
  have hP := partitionGenFun_mul_qPochInfPS ℂ
  have hmul : qPochInfPS ℂ * r4hG ℂ (fun _ => True) =
      qPochInfPS ℂ * partitionGenFun ℂ := by
    calc
      _ = 1 := hG
      _ = partitionGenFun ℂ * qPochInfPS ℂ := hP.symm
      _ = _ := mul_comm _ _
  exact (isUnit_qPochInfPS ℂ).mul_right_inj.mp hmul

private theorem r4Partition_eval_e (q : ℂ) (hq : ‖q‖ < 1) :
    r4hEval (partitionGenFun ℂ) q (1 / eulerF q) := by
  have h :=
    RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_partitionGenFun q hq
  rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
  simpa only [r4hEval,eulerF,qPochInf,RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor] using h

private theorem r4Section4_coeff_e (n : ℕ) :
    (r4hSection4 (r4hC ℂ)).coeff n = (ch04V (5*n+4) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC,map_mul,r4hP_map,r4hG_map]
  simp only [r4hSection4,PowerSeries.coeff_mk]
  rw [← hmap,PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4hV_coeff (5*n+4)).symm

/-- Residue-4 section as (theta numerators) × partition series. -/
private theorem r4Section4_eq_e :
    r4hSection4 (r4hC ℂ) =
      (r4hT 8 67 5 + -r4hT 17 58 2) * partitionGenFun ℂ := by
  have hA : r4hT 17 58 0 * r4hG ℂ (fun _ => True) = r4hG ℂ r4hAllowedA := by
    rw [r4hT_triple 17 58 75 (by decide) (by decide) (by decide) (by decide)]
    exact r4hP_G_complement ℂ _
  have hB : r4hT 8 67 0 * r4hG ℂ (fun _ => True) = r4hG ℂ r4hAllowedB := by
    rw [r4hT_triple 8 67 75 (by decide) (by decide) (by decide) (by decide)]
    exact r4hP_G_complement ℂ _
  rw [r4hC_section4, ← hA, ← hB, r4hT_shift 8 67 5, r4hT_shift 17 58 2,
    r4G_all_eq_partition_e]
  ring

theorem entry_4_2_2_e (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (41) 0 q) ∧ Summable (ch04AlternatingTerm 75 (59) 0 q) ∧
    HasSum (fun n : ℕ => (ch04V (5 * n + 4) : ℂ) * q ^ n)
      (-(q ^ 2 * ((∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) - q ^ 3 * (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq41 : ‖(-(q^58)) * (-(q^17))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq59 : ‖(-(q^67)) * (-(q^8))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs41 : Summable (ch04AlternatingTerm 75 (41) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^58)) (-(q^17)) hq41).congr
      (fun n => (ch04AlternatingTerm_58_17 q n).symm)
  have hs59 : Summable (ch04AlternatingTerm 75 (59) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^67)) (-(q^8)) hq59).congr
      (fun n => (ch04AlternatingTerm_67_8 q n).symm)
  have htheta41 : (∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) =
      RNotes.ramanujanTheta (-(q^17)) (-(q^58)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^58)) (-(q^17)) n from
      tsum_congr (fun n => ch04AlternatingTerm_58_17 q n)]
    exact ramanujanTheta_swap (-(q^58)) (-(q^17))
  have htheta59 : (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n) =
      RNotes.ramanujanTheta (-(q^8)) (-(q^67)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^67)) (-(q^8)) n from
      tsum_congr (fun n => ch04AlternatingTerm_67_8 q n)]
    exact ramanujanTheta_swap (-(q^67)) (-(q^8))
  have hhas : HasSum (fun n : ℕ => (ch04V (5 * n + 4) : ℂ) * q ^ n)
      (-(q ^ 2 * ((RNotes.ramanujanTheta (-(q^17)) (-(q^58))) -
        q ^ 3 * (RNotes.ramanujanTheta (-(q^8)) (-(q^67)))) / eulerF q)) := by
    have hA2 := r4hT_eval 17 58 2 (by decide) (by decide) q hq
    have hB5 := r4hT_eval 8 67 5 (by decide) (by decide) q hq
    have hprod := r4hEval_mul (r4hEval_add hB5 (r4Eval_neg_e hA2)) (r4Partition_eval_e q hq)
    rw [← r4Section4_eq_e] at hprod
    unfold r4hEval at hprod
    simp only [r4Section4_coeff_e] at hprod
    have hval :
        (q^5 * RNotes.ramanujanTheta (-(q^8)) (-(q^67)) +
            -(q^2 * RNotes.ramanujanTheta (-(q^17)) (-(q^58)))) * (1 / eulerF q) =
          -(q ^ 2 * ((RNotes.ramanujanTheta (-(q^17)) (-(q^58))) -
            q ^ 3 * (RNotes.ramanujanTheta (-(q^8)) (-(q^67)))) / eulerF q) := by
      ring
    rw [hval] at hprod
    exact hprod
  exact ⟨heuler, hs41, hs59, by rw [htheta41, htheta59]; exact hhas⟩

end
end RamanujanLostNotebook.PartI


