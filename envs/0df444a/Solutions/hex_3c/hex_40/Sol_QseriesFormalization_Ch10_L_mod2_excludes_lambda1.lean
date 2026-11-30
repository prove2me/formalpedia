-- Prove2me | solution 1 for QseriesFormalization.Ch10.L_mod2_excludes_lambda1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:47:33.522441+00:00
-- url     : https://prove2.me/submissions/9026cc5f-3fd2-4e1d-8253-f9b831e54c45

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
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


section
namespace QseriesFormalization
namespace Ch10
private theorem intCast_zmod2_eq_of_mod_eq (a b : Int) (h : a % 2 = b % 2) :
    (↑a : ZMod 2) = (↑b : ZMod 2) :=
  (ZMod.intCast_eq_intCast_iff' a b 2).2 h
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) (hL : InL x) :
    discreteLog (toF4 x) = 0 ∨ discreteLog (toF4 x) = 2 := by
  rcases hL with ⟨m, hm⟩
  have hodd : (x.a + x.b) % 2 = 1 := by
    have hsum : x.a + x.b = 1 + 2 * (5 * m + 2 * x.a) := by
      omega
    rw [hsum]
    omega
  by_cases ha0 : x.a % 2 = 0
  · have hb1 : x.b % 2 = 1 := by
      omega
    have haZ : (↑x.a : ZMod 2) = 0 := by
      simpa using intCast_zmod2_eq_of_mod_eq x.a 0 (by omega)
    have hbZ : (↑x.b : ZMod 2) = 1 := by
      simpa using intCast_zmod2_eq_of_mod_eq x.b 1 (by omega)
    right
    unfold toF4
    rw [haZ, hbZ]
    decide
  · have ha1 : x.a % 2 = 1 := by
      omega
    have hb0 : x.b % 2 = 0 := by
      omega
    have haZ : (↑x.a : ZMod 2) = 1 := by
      simpa using intCast_zmod2_eq_of_mod_eq x.a 1 (by omega)
    have hbZ : (↑x.b : ZMod 2) = 0 := by
      simpa using intCast_zmod2_eq_of_mod_eq x.b 0 (by omega)
    left
    unfold toF4
    rw [haZ, hbZ]
    decide
end QseriesFormalization.Ch10
