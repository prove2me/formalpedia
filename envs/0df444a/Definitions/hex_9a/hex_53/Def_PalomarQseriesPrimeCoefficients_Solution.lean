-- Prove2me | Definitions.hex_9a.hex_53.Def_PalomarQseriesPrimeCoefficients_Solution
-- name    : PalomarQseriesPrimeCoefficients_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T00:27:58.458459+00:00
-- url     : https://prove2.me/theorems/9a535af8-33ee-5df8-9f44-82c7029bd05e
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/Solution.lean

import Definitions.hex_fa.hex_35.Def_PalomarQseriesPrimeCoefficients_Public
import Definitions.hex_a4.hex_b2.Def_PalomarQseriesPrimeCoefficients
import Theorems.hex_45.hex_ca.Thm_QseriesFormalization_Ch10_GeometricSectorCert_reflected_lift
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
import Theorems.hex_3b.hex_4e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_kr_packConeAtom
import Theorems.hex_bc.hex_6d.Thm_QseriesFormalization_Ch10_detPhi_neg_right
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.GeometricSectorCert.reflected_lift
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
attribute [local simp] QseriesFormalization.Ch10.PrimeFinAtom.kr_packConeAtom
attribute [local simp] QseriesFormalization.Ch10.detPhi_neg_right
attribute [local simp] QseriesFormalization.Ch10.epsUnit_inv_val
attribute [local simp] QseriesFormalization.Ch10.epsUnit_val
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.norm_epsInvNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta


set_option autoImplicit true
namespace PalomarQseriesPrimeCoefficients
noncomputable section
abbrev InternalPhi := QseriesFormalization.Ch10.PhiInt
def toInternalPhi (x : PhiInt) : InternalPhi :=
  ⟨x.a, x.b⟩
def fromInternalPhi (x : InternalPhi) : PhiInt :=
  ⟨x.a, x.b⟩
theorem toInternal_fromInternal (x : InternalPhi) :
    toInternalPhi (fromInternalPhi x) = x := by
  cases x
  rfl
theorem epsMul_eq_internal (x : PhiInt) :
    toInternalPhi (epsMul x) =
      QseriesFormalization.Ch10.epsMul (toInternalPhi x) := by
  rfl
theorem epsInvMul_eq_internal (x : PhiInt) :
    toInternalPhi (epsInvMul x) =
      QseriesFormalization.Ch10.epsInvMul (toInternalPhi x) := by
  rfl
theorem epsNatMul_eq_internal (n : Nat) (x : PhiInt) :
    toInternalPhi (epsNatMul n x) =
      QseriesFormalization.Ch10.epsNatMul n (toInternalPhi x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [epsNatMul, QseriesFormalization.Ch10.epsNatMul,
        epsMul_eq_internal, ih]
theorem epsInvNatMul_eq_internal (n : Nat) (x : PhiInt) :
    toInternalPhi (epsInvNatMul n x) =
      QseriesFormalization.Ch10.epsInvNatMul n (toInternalPhi x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [epsInvNatMul, QseriesFormalization.Ch10.epsInvNatMul,
        epsInvMul_eq_internal, ih]
theorem epsZPowMul_eq_internal (m : Int) (x : PhiInt) :
    toInternalPhi (epsZPowMul m x) =
      QseriesFormalization.Ch10.epsZPowMul m (toInternalPhi x) := by
  cases m with
  | ofNat n => exact epsNatMul_eq_internal n x
  | negSucc n => exact epsInvNatMul_eq_internal (n + 1) x
theorem sameWindowSign_iff_internal (x : PhiInt) :
    SameWindowSign x ↔
      QseriesFormalization.Ch10.SameWindowSign (toInternalPhi x) := by
  rfl
def toInternalGeometric {x : PhiInt} (c : GeometricSectorCert x) :
    QseriesFormalization.Ch10.GeometricSectorCert (toInternalPhi x) where
  lift := c.lift
  normalized := by
    have h := (sameWindowSign_iff_internal
      (epsZPowMul (-c.lift) x)).mp c.normalized
    simpa only [epsZPowMul_eq_internal] using h
def fromInternalGeometric {x : InternalPhi}
    (c : QseriesFormalization.Ch10.GeometricSectorCert x) :
    GeometricSectorCert (fromInternalPhi x) where
  lift := c.lift
  normalized := by
    have hmap :
        toInternalPhi
            (epsZPowMul (-c.lift) (fromInternalPhi x)) =
          QseriesFormalization.Ch10.epsZPowMul (-c.lift) x := by
      rw [epsZPowMul_eq_internal, toInternal_fromInternal]
    apply (sameWindowSign_iff_internal _).mpr
    rw [hmap]
    exact c.normalized
end
end PalomarQseriesPrimeCoefficients


