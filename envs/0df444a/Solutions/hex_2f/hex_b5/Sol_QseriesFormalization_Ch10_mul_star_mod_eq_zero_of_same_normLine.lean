-- Prove2me | solution 1 for QseriesFormalization.Ch10.mul_star_mod_eq_zero_of_same_normLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:44:19.163855+00:00
-- url     : https://prove2.me/submissions/7e84546b-17bc-4a95-8393-daba95ce6772

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
import Theorems.hex_a4.hex_83.Thm_QseriesFormalization_Ch10_PhiInt_intCast_b
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_b7.hex_32.Thm_QseriesFormalization_Ch10_PhiInt_norm_phi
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
section
namespace QseriesFormalization
namespace Ch10
private theorem two_ne_zero_zmod_of_prime_mod10_one
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    (2 : ZMod p) ≠ 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro hzero
  have hdiv : p ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
  have hp_two_le := hp.two_le
  omega
private theorem four_ne_zero_zmod_of_prime_mod10_one
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    (4 : ZMod p) ≠ 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro hzero
  have hdiv : p ∣ 4 :=
    (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using hzero)
  have hp_le : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdiv
  have hp_two_le := hp.two_le
  omega
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hline :
      (normLineMinus p t x = 0 ∧ normLineMinus p t y = 0) ∨
      (normLinePlus p t x = 0 ∧ normLinePlus p t y = 0)) :
    (((y * PhiInt.star x).a : Int) : ZMod p) = 0 ∧
      (((y * PhiInt.star x).b : Int) : ZMod p) = 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have htwo := two_ne_zero_zmod_of_prime_mod10_one hp hp10
  have hfour := four_ne_zero_zmod_of_prime_mod10_one hp hp10
  have htzero : t ^ 2 - 5 = 0 := sub_eq_zero.mpr ht.symm
  rcases hline with hminus | hplus
  · simp only [normLineMinus] at hminus
    have hx :
        2 * (x.a : ZMod p) = -(1 - t) * (x.b : ZMod p) := by
      linear_combination hminus.1
    have hy :
        2 * (y.a : ZMod p) = -(1 - t) * (y.b : ZMod p) := by
      linear_combination hminus.2
    constructor
    · have h4a :
          (4 : ZMod p) * (((y * PhiInt.star x).a : Int) : ZMod p) = 0 := by
        simp only [PhiInt.mul_a, PhiInt.star]
        push_cast
        calc
          (4 : ZMod p) *
              ((y.a : ZMod p) * ((x.a : ZMod p) + (x.b : ZMod p)) +
                (y.b : ZMod p) * (-(x.b : ZMod p))) =
              (2 * (y.a : ZMod p)) * (2 * (x.a : ZMod p)) +
                2 * (2 * (y.a : ZMod p)) * (x.b : ZMod p) -
                4 * (y.b : ZMod p) * (x.b : ZMod p) := by ring
          _ = (t ^ 2 - 5) * (y.b : ZMod p) * (x.b : ZMod p) := by
            rw [hx, hy]
            ring
          _ = 0 := by rw [htzero]; simp
      exact (mul_eq_zero.mp h4a).resolve_left hfour
    · have h2b :
          (2 : ZMod p) * (((y * PhiInt.star x).b : Int) : ZMod p) = 0 := by
        simp only [PhiInt.mul_b, PhiInt.star]
        push_cast
        calc
          (2 : ZMod p) *
              ((y.a : ZMod p) * (-(x.b : ZMod p)) +
                (y.b : ZMod p) * ((x.a : ZMod p) + (x.b : ZMod p)) +
                (y.b : ZMod p) * (-(x.b : ZMod p))) =
              -(2 * (y.a : ZMod p)) * (x.b : ZMod p) +
                (y.b : ZMod p) * (2 * (x.a : ZMod p)) := by ring
          _ = 0 := by rw [hx, hy]; ring
      exact (mul_eq_zero.mp h2b).resolve_left htwo
  · simp only [normLinePlus] at hplus
    have hx :
        2 * (x.a : ZMod p) = -(1 + t) * (x.b : ZMod p) := by
      linear_combination hplus.1
    have hy :
        2 * (y.a : ZMod p) = -(1 + t) * (y.b : ZMod p) := by
      linear_combination hplus.2
    constructor
    · have h4a :
          (4 : ZMod p) * (((y * PhiInt.star x).a : Int) : ZMod p) = 0 := by
        simp only [PhiInt.mul_a, PhiInt.star]
        push_cast
        calc
          (4 : ZMod p) *
              ((y.a : ZMod p) * ((x.a : ZMod p) + (x.b : ZMod p)) +
                (y.b : ZMod p) * (-(x.b : ZMod p))) =
              (2 * (y.a : ZMod p)) * (2 * (x.a : ZMod p)) +
                2 * (2 * (y.a : ZMod p)) * (x.b : ZMod p) -
                4 * (y.b : ZMod p) * (x.b : ZMod p) := by ring
          _ = (t ^ 2 - 5) * (y.b : ZMod p) * (x.b : ZMod p) := by
            rw [hx, hy]
            ring
          _ = 0 := by rw [htzero]; simp
      exact (mul_eq_zero.mp h4a).resolve_left hfour
    · have h2b :
          (2 : ZMod p) * (((y * PhiInt.star x).b : Int) : ZMod p) = 0 := by
        simp only [PhiInt.mul_b, PhiInt.star]
        push_cast
        calc
          (2 : ZMod p) *
              ((y.a : ZMod p) * (-(x.b : ZMod p)) +
                (y.b : ZMod p) * ((x.a : ZMod p) + (x.b : ZMod p)) +
                (y.b : ZMod p) * (-(x.b : ZMod p))) =
              -(2 * (y.a : ZMod p)) * (x.b : ZMod p) +
                (y.b : ZMod p) * (2 * (x.a : ZMod p)) := by ring
          _ = 0 := by rw [hx, hy]; ring
      exact (mul_eq_zero.mp h2b).resolve_left htwo
end QseriesFormalization.Ch10
