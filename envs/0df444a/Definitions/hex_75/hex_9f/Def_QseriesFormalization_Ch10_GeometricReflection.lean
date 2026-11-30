-- Prove2me | Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
-- name    : QseriesFormalization_Ch10_GeometricReflection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:20:34.078865+00:00
-- url     : https://prove2.me/theorems/759f3831-2f80-432d-be7a-15308afef32b
-- title:
--   Ch10 Geometric Reflection
-- statement:
--   Definitions and structural lemmas for Ch10 Geometric Reflection, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_GeometricReflection.lean

import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Mathlib.Tactic
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
import Theorems.hex_a4.hex_83.Thm_QseriesFormalization_Ch10_PhiInt_intCast_b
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
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_af.hex_e3.Thm_QseriesFormalization_Ch10_epsZPowMul_add
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_b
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
attribute [local simp] QseriesFormalization.Ch10.epsUnit_inv_val
attribute [local simp] QseriesFormalization.Ch10.epsUnit_val
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.norm_epsInvNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta


set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
theorem PhiInt.star_epsMul (x : PhiInt) :
    PhiInt.star (epsMul x) = epsInvMul (PhiInt.star x) := by
  ext <;> simp [PhiInt.star, epsMul, epsInvMul] <;> ring
theorem PhiInt.star_epsInvMul (x : PhiInt) :
    PhiInt.star (epsInvMul x) = epsMul (PhiInt.star x) := by
  ext <;> simp [PhiInt.star, epsMul, epsInvMul] <;> ring
theorem PhiInt.star_epsNatMul (n : Nat) (x : PhiInt) :
    PhiInt.star (epsNatMul n x) = epsInvNatMul n (PhiInt.star x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [epsNatMul, epsInvNatMul, PhiInt.star_epsMul, ih]
theorem PhiInt.star_epsInvNatMul (n : Nat) (x : PhiInt) :
    PhiInt.star (epsInvNatMul n x) = epsNatMul n (PhiInt.star x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [epsInvNatMul, epsNatMul, PhiInt.star_epsInvMul, ih]
theorem PhiInt.star_epsZPowMul (m : Int) (x : PhiInt) :
    PhiInt.star (epsZPowMul m x) = epsZPowMul (-m) (PhiInt.star x) := by
  cases m with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
          rw [show -(Int.ofNat (n + 1)) = Int.negSucc n by
            rw [Int.negSucc_eq, Int.ofNat_eq_natCast]
            push_cast
            ring]
          simpa [epsZPowMul] using PhiInt.star_epsNatMul (n + 1) x
  | negSucc n =>
      rw [show -(Int.negSucc n) = Int.ofNat (n + 1) by
        rw [Int.negSucc_eq, Int.ofNat_eq_natCast]
        push_cast
        ring]
      simpa [epsZPowMul] using PhiInt.star_epsInvNatMul (n + 1) x
theorem Tr_epsMul_star (x : PhiInt) :
    Tr (epsMul (PhiInt.star x)) = -windowComp x := by
  simp [Tr, windowComp, epsMul, PhiInt.star]
  ring
theorem windowComp_epsMul_star (x : PhiInt) :
    windowComp (epsMul (PhiInt.star x)) = -Tr x := by
  simp [Tr, windowComp, epsMul, PhiInt.star]
  ring
theorem sameWindowSign_epsMul_star {x : PhiInt}
    (h : SameWindowSign x) : SameWindowSign (epsMul (PhiInt.star x)) := by
  simp only [SameWindowSign] at h ⊢
  rw [Tr_epsMul_star, windowComp_epsMul_star]
  rcases h with h | h
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
def GeometricSectorCert.reflected {x : PhiInt}
    (c : GeometricSectorCert x) : GeometricSectorCert (PhiInt.star x) where
  lift := -c.lift - 1
  normalized := by
    have hsame := sameWindowSign_epsMul_star c.normalized
    have heq :
        epsZPowMul (-(-c.lift - 1)) (PhiInt.star x) =
          epsMul (PhiInt.star (epsZPowMul (-c.lift) x)) := by
      rw [PhiInt.star_epsZPowMul]
      rw [show -(-c.lift) = c.lift by ring]
      rw [show -(-c.lift - 1) = 1 + c.lift by ring]
      rw [epsZPowMul_add]
      simp [epsZPowMul, epsNatMul]
    rw [heq]
    exact hsame
end Ch10
end QseriesFormalization


