-- Prove2me | solution 1 for QseriesFormalization.Ch10.BCoeff_eq_signed_atom_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:34.346123+00:00
-- url     : https://prove2.me/submissions/46a4736c-b858-48eb-ac66-ec9be938c603

import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Theorems.hex_b3.hex_2e.Thm_QseriesFormalization_Ch10_BCoeff_eq_atom_sums
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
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
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta


section
namespace QseriesFormalization
namespace Ch10
private theorem finset_sum_eq_sign_mul_card
    {X : Type} [DecidableEq X] (S : Finset X) (w : X → Int) (s : Int)
    (h : ∀ x ∈ S, w x = s) :
    S.sum w = s * (S.card : Int) := by
  calc
    S.sum w = S.sum (fun _ => s) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact h x hx
    _ = s * (S.card : Int) := by simp [mul_comm]
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (N : Nat) (s : Int)
    (hA : ∀ q ∈ AAtoms N, AAtomWeight q = s)
    (hD : ∀ q ∈ DAtoms N, DAtomWeight q = s) :
    BCoeff N = s * (atomCount N : Int) := by
  rw [BCoeff_eq_atom_sums,
    finset_sum_eq_sign_mul_card (AAtoms N) AAtomWeight s hA,
    finset_sum_eq_sign_mul_card (DAtoms N) DAtomWeight s hD]
  simp only [atomCount, Nat.cast_add]
  ring
end QseriesFormalization.Ch10
