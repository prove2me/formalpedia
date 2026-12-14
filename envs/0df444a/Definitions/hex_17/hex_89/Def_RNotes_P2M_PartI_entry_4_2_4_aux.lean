-- Prove2me | Definitions.hex_17.hex_89.Def_RNotes_P2M_PartI_entry_4_2_4_aux
-- name    : RNotes_P2M_PartI_entry_4_2_4_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:18:50.166103+00:00
-- url     : https://prove2.me/theorems/17890228-efa1-59f6-8f3e-8943026a1f27
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_2_4_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_2_4_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_2_4_aux of the rnote repository at d8d674d3.

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_10.hex_42.Def_RNotes_P2M_PartI_corollary_4_2_2_f
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Shared machinery for the five-section u coefficients (Entry 4.2.4)

The five nodes `entry_4_2_4_a` ... `entry_4_2_4_e` all evaluate the residue sections of
`r4uC` against the Euler product.  The common ingredients are collected here so that the
five files only contain their own theta identifications and section identities.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

set_option maxHeartbeats 1000000

theorem r4u4_P_all_eq_eulerPS :
    r4uP ℂ (fun _ => True) = qPochInfPS ℂ := by
  apply r4uEval_unique _ _ (fun q => RNotes.eulerFunction q)
  · intro q hq
    simpa only [r4uA_all] using r4uP_eval (fun _ => True) q hq
  · intro q hq
    have h :=
      RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_qPochInfPS q
        (by linarith : ‖q‖ < 1)
    rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
    simpa only [r4uEval, RNotes.eulerFunction] using h

theorem r4u4_G_all_eq_partition :
    r4uG ℂ (fun _ => True) = partitionGenFun ℂ := by
  have hG : qPochInfPS ℂ * r4uG ℂ (fun _ => True) = 1 := by
    simpa only [r4u4_P_all_eq_eulerPS] using r4uPG ℂ (fun _ => True)
  have hP := partitionGenFun_mul_qPochInfPS ℂ
  have hmul : qPochInfPS ℂ * r4uG ℂ (fun _ => True) =
      qPochInfPS ℂ * partitionGenFun ℂ := by
    calc
      _ = 1 := hG
      _ = partitionGenFun ℂ * qPochInfPS ℂ := hP.symm
      _ = _ := mul_comm _ _
  exact (isUnit_qPochInfPS ℂ).mul_right_inj.mp hmul

theorem r4u4_partition_eval (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (partitionGenFun ℂ) q (1 / eulerF q) := by
  have h :=
    RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_partitionGenFun q hq
  rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
  simpa only [r4uEval, eulerF, qPochInf, RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor] using h

theorem r4u4_G_all_eval (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (r4uG ℂ (fun _ => True)) q (1 / eulerF q) := by
  rw [r4u4_G_all_eq_partition]
  exact r4u4_partition_eval q hq

theorem r4u4_Eval_add {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4uEval p q z) (hr : r4uEval r q w) : r4uEval (p+r) q (z+w) := by
  unfold r4uEval at hp hr ⊢
  refine (hp.add hr).congr_fun ?_
  intro n
  simp [add_mul]

theorem r4u4_Eval_neg {p : PowerSeries ℂ} {q z : ℂ}
    (hp : r4uEval p q z) : r4uEval (-p) q (-z) := by
  unfold r4uEval at hp ⊢
  simpa using hp.neg

theorem r4u4_HasSum_X_mul (P : PowerSeries ℂ) (q p : ℂ)
    (hP : HasSum (fun n : ℕ => P.coeff n * q ^ n) p) :
    HasSum (fun n : ℕ => (PowerSeries.X * P).coeff n * q ^ n) (q * p) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul,
    zero_mul, sub_zero]
  have hfun : (fun n : ℕ => (PowerSeries.X * P).coeff (n + 1) * q ^ (n + 1)) =
      fun n => q * (P.coeff n * q ^ n) := by
    funext n; rw [PowerSeries.coeff_succ_X_mul, pow_succ]; ring
  rw [hfun]
  exact hP.mul_left q

theorem r4u4_Eval_X_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X * p) q (q * w) := by
  unfold r4uEval at h ⊢
  exact r4u4_HasSum_X_mul p q w h

theorem r4u4_Eval_Xpow_mul (k : ℕ) : ∀ {p : PowerSeries ℂ} {q w : ℂ},
    r4uEval p q w → r4uEval (PowerSeries.X^k * p) q (q^k * w) := by
  induction k with
  | zero => intro p q w h; simpa using h
  | succ k ih =>
      intro p q w h
      have h1 := r4u4_Eval_X_mul (p := PowerSeries.X^k * p) (q := q) (w := q^k * w) (ih h)
      rw [show PowerSeries.X * (PowerSeries.X^k * p) = PowerSeries.X^(k+1) * p by ring] at h1
      rw [show q * (q^k * w) = q^(k+1) * w by ring] at h1
      exact h1

theorem r4u4_Eval_X2_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X^2 * p) q (q^2 * w) := by
  have h1 := r4u4_Eval_X_mul h
  have h2 := r4u4_Eval_X_mul h1
  rw [show PowerSeries.X^2 * p = PowerSeries.X * (PowerSeries.X * p) by ring]
  rw [show q * (q * w) = q^2 * w by ring] at h2
  exact h2

theorem r4u4_Eval_X3_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X^3 * p) q (q^3 * w) := by
  have h1 := r4u4_Eval_X_mul h
  have h2 := r4u4_Eval_X_mul h1
  have h3 := r4u4_Eval_X_mul h2
  rw [show PowerSeries.X^3 * p = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * p)) by ring]
  rw [show q * (q * (q * w)) = q^3 * w by ring] at h3
  exact h3

theorem r4u4_Eval_X4_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X^4 * p) q (q^4 * w) := by
  have h1 := r4u4_Eval_X_mul h
  have h2 := r4u4_Eval_X_mul h1
  have h3 := r4u4_Eval_X_mul h2
  have h4 := r4u4_Eval_X_mul h3
  rw [show PowerSeries.X^4 * p =
      PowerSeries.X * (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * p))) by ring]
  rw [show q * (q * (q * (q * w))) = q^4 * w by ring] at h4
  exact h4

theorem r4u4_Eval_X8_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X^8 * p) q (q^8 * w) := by
  have h1 := r4u4_Eval_X_mul h
  have h2 := r4u4_Eval_X_mul h1
  have h3 := r4u4_Eval_X_mul h2
  have h4 := r4u4_Eval_X_mul h3
  have h5 := r4u4_Eval_X_mul h4
  have h6 := r4u4_Eval_X_mul h5
  have h7 := r4u4_Eval_X_mul h6
  have h8 := r4u4_Eval_X_mul h7
  rw [show PowerSeries.X^8 * p =
      PowerSeries.X * (PowerSeries.X * (PowerSeries.X * (PowerSeries.X *
        (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * p))))))) by ring]
  rw [show q * (q * (q * (q * (q * (q * (q * (q * w))))))) = q^8 * w by ring] at h8
  exact h8

theorem r4u4_ramanujanTheta_swap (a b : ℂ) :
    RNotes.ramanujanTheta a b = RNotes.ramanujanTheta b a := by
  rw [RNotes.ramanujanTheta, RNotes.ramanujanTheta]
  calc
    (∑' n : ℤ, RNotes.ramanujanThetaTerm a b n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm a b (-n) := by
      exact ((Equiv.neg ℤ).tsum_eq (RNotes.ramanujanThetaTerm a b)).symm
    _ = ∑' n : ℤ, RNotes.ramanujanThetaTerm b a n := by
      exact tsum_congr fun n => RNotes.ramanujanThetaTerm_swap_neg a b n

theorem r4u4_G_complement_eval (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hm : a + b = m) (hab : a ≠ b) (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (r4uG ℂ (fun k => ¬ r4uTriple a b m k)) q
      (RNotes.ramanujanTheta (-(q^a)) (-(q^b)) / eulerF q) := by
  have h := r4uP_G_complement ℂ (r4uTriple a b m)
  rw [← r4uT_triple a b m ha hb hm hab] at h
  rw [← h]
  have ht := r4uT_eval a b 0 ha hb q hq
  rw [pow_zero, one_mul] at ht
  have hprod := r4uEval_mul ht (r4u4_G_all_eval q hq)
  simpa only [div_eq_mul_inv, one_mul] using hprod

theorem r4u4_SectionR_coeff (R n : ℕ) :
    (r4uSectionR R (r4uC ℂ)).coeff n = (ch04U (5*n+R) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4uC ℤ) = r4uC ℂ := by
    simp only [r4uC, map_mul, r4uP_map, r4uG_map]
  simp only [r4uSectionR, PowerSeries.coeff_mk]
  rw [← hmap, PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4uU_coeff (5*n+R)).symm

end
end RamanujanLostNotebook.PartI


