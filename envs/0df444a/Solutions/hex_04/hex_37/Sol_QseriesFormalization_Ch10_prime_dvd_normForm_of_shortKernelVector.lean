-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_dvd_normForm_of_shortKernelVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:09:44.00172+00:00
-- url     : https://prove2.me/submissions/69e95f50-4749-4210-b36a-b30c016b8ddd

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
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



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2)
    (v : ShortKernelVector p t) :
    (p : Int) ∣ v.x ^ 2 + v.x * v.y - v.y ^ 2 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hlinear :
      (2 : ZMod p) * (v.x : ZMod p) + (v.y : ZMod p) =
        t * (v.y : ZMod p) := by
    linear_combination v.kernel
  have hsquare :
      ((2 : ZMod p) * (v.x : ZMod p) + (v.y : ZMod p)) ^ 2 =
        (t * (v.y : ZMod p)) ^ 2 := by
    exact congrArg (fun z : ZMod p => z ^ 2) hlinear
  have hfour :
      (4 : ZMod p) *
        ((v.x ^ 2 + v.x * v.y - v.y ^ 2 : Int) : ZMod p) = 0 := by
    push_cast
    calc
      (4 : ZMod p) *
          ((v.x : ZMod p) ^ 2 + (v.x : ZMod p) * (v.y : ZMod p) -
            (v.y : ZMod p) ^ 2) =
          ((2 : ZMod p) * (v.x : ZMod p) + (v.y : ZMod p)) ^ 2 -
            5 * (v.y : ZMod p) ^ 2 := by ring
      _ = (t * (v.y : ZMod p)) ^ 2 - 5 * (v.y : ZMod p) ^ 2 := by
        rw [hsquare]
      _ = 0 := by rw [ht]; ring
  have hp_gt_four : 4 < p := by
    have hp_two_le := hp.two_le
    omega
  have hfour_ne : (4 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 4 :=
      (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using hzero)
    have := Nat.le_of_dvd (by norm_num : 0 < 4) hdiv
    omega
  have hnorm_mod :
      ((v.x ^ 2 + v.x * v.y - v.y ^ 2 : Int) : ZMod p) = 0 :=
    (mul_eq_zero.mp hfour).resolve_left hfour_ne
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd
    (v.x ^ 2 + v.x * v.y - v.y ^ 2) p).mp hnorm_mod
end QseriesFormalization.Ch10
