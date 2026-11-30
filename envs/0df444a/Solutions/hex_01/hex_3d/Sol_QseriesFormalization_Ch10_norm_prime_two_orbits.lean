-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_prime_two_orbits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:06:35.712535+00:00
-- url     : https://prove2.me/submissions/2df97341-d8d2-43d7-9757-71aede284035

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
import Theorems.hex_a4.hex_83.Thm_QseriesFormalization_Ch10_PhiInt_intCast_b
import Theorems.hex_35.hex_78.Thm_QseriesFormalization_Ch10_normLine_cases_of_norm_eq_neg_prime
import Theorems.hex_df.hex_d8.Thm_QseriesFormalization_Ch10_normLineMinus_star
import Theorems.hex_00.hex_94.Thm_QseriesFormalization_Ch10_normLinePlus_star
import Theorems.hex_88.hex_7b.Thm_QseriesFormalization_Ch10_exists_norm_one_quotient_of_same_normLine
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_b7.hex_32.Thm_QseriesFormalization_Ch10_PhiInt_norm_phi
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.norm_phi
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta


attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_b

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int)) :
    (∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * x) ∨
      (∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * PhiInt.star x) := by
  have hxlines := normLine_cases_of_norm_eq_neg_prime hp ht hxnorm
  have hylines := normLine_cases_of_norm_eq_neg_prime hp ht hynorm
  rcases hxlines with hxm | hxp <;> rcases hylines with hym | hyp
  · left
    exact exists_norm_one_quotient_of_same_normLine hp hp10 ht hxnorm hynorm
      (Or.inl ⟨hxm, hym⟩)
  · right
    have hstar_norm : PhiInt.norm (PhiInt.star x) = -(p : Int) := by
      rw [PhiInt.norm_star, hxnorm]
    exact exists_norm_one_quotient_of_same_normLine hp hp10 ht hstar_norm hynorm
      (Or.inr ⟨by simpa [normLinePlus_star] using hxm, hyp⟩)
  · right
    have hstar_norm : PhiInt.norm (PhiInt.star x) = -(p : Int) := by
      rw [PhiInt.norm_star, hxnorm]
    exact exists_norm_one_quotient_of_same_normLine hp hp10 ht hstar_norm hynorm
      (Or.inl ⟨by simpa [normLineMinus_star] using hxp, hym⟩)
  · left
    exact exists_norm_one_quotient_of_same_normLine hp hp10 ht hxnorm hynorm
      (Or.inr ⟨hxp, hyp⟩)
end QseriesFormalization.Ch10
