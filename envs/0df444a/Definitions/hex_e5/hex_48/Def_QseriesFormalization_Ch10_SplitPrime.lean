-- Prove2me | Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
-- name    : QseriesFormalization_Ch10_SplitPrime
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T20:01:59.019142+00:00
-- url     : https://prove2.me/theorems/e54865f5-8544-5de4-b946-2bd6c9f5a008
-- title:
--   Ch10 Split Prime
-- statement:
--   Definitions and structural lemmas for Ch10 Split Prime, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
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
namespace QseriesFormalization
namespace Ch10
structure SplitPrimeCert (p : Nat) where
  π : PhiInt
  hp : Nat.Prime p
  hp10 : p % 10 = 1
  hnorm : PhiInt.norm π = (p : Int) ∨ PhiInt.norm π = -(p : Int)
  hmod2 : toF4 π ≠ (0, 0)
namespace PhiInt
theorem four_dvd_norm_of_toF4_eq_zero {x : PhiInt} (hx : toF4 x = (0, 0)) :
    (4 : Int) ∣ PhiInt.norm x := by
  have haZ : (x.a : ZMod 2) = 0 := by
    simpa [toF4] using congrArg Prod.fst hx
  have hbZ : (x.b : ZMod 2) = 0 := by
    simpa [toF4] using congrArg Prod.snd hx
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd x.a 2).mp haZ with ⟨a0, ha⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd x.b 2).mp hbZ with ⟨b0, hb⟩
  refine ⟨a0 ^ 2 + a0 * b0 - b0 ^ 2, ?_⟩
  simp [PhiInt.norm, ha, hb]
  ring
end PhiInt
theorem not_four_dvd_int_of_mod10_eq_one {p : Nat} (hp10 : p % 10 = 1) :
    ¬ (4 : Int) ∣ (p : Int) := by
  intro h4
  rcases h4 with ⟨k, hk⟩
  have hp2 : p % 2 = 1 := by omega
  have hp2z_nat : ((p % 2 : Nat) : Int) = 1 := by
    norm_num [hp2]
  have hp2z : ((p : Int) % 2) = 1 := by
    simpa using hp2z_nat
  have hp2zero : ((p : Int) % 2) = 0 := by
    rw [hk]
    omega
  omega
theorem split_prime_mod2_nonzero
    {p : Nat} (_hp : Nat.Prime p) (hp10 : p % 10 = 1) {π : PhiInt}
    (hnorm : PhiInt.norm π = (p : Int) ∨ PhiInt.norm π = -(p : Int)) :
    toF4 π ≠ (0, 0) := by
  intro hzero
  have h4norm : (4 : Int) ∣ PhiInt.norm π :=
    PhiInt.four_dvd_norm_of_toF4_eq_zero hzero
  have h4p : (4 : Int) ∣ (p : Int) := by
    rcases hnorm with hnorm | hnorm
    · simpa [hnorm] using h4norm
    · exact dvd_neg.mp (by simpa [hnorm] using h4norm)
  exact not_four_dvd_int_of_mod10_eq_one hp10 h4p
def SplitPrimeCert.ofGenerator
    (p : Nat) (π : PhiInt) (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    (hnorm : PhiInt.norm π = (p : Int) ∨ PhiInt.norm π = -(p : Int)) :
    SplitPrimeCert p where
  π := π
  hp := hp
  hp10 := hp10
  hnorm := hnorm
  hmod2 := split_prime_mod2_nonzero hp hp10 hnorm
end Ch10
end QseriesFormalization


