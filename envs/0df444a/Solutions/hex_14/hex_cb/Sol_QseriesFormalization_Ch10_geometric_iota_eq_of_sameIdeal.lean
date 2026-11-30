-- Prove2me | solution 1 for QseriesFormalization.Ch10.geometric_iota_eq_of_sameIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:07.438707+00:00
-- url     : https://prove2.me/submissions/68a685de-08c7-4095-93d5-3dab3ca47b4c

import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Mathlib.Tactic
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Theorems.hex_87.hex_30.Thm_QseriesFormalization_Ch10_GeometricSectorCert_lift_unique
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
import Theorems.hex_04.hex_b6.Thm_QseriesFormalization_Ch10_epsZPowMul_neg
import Theorems.hex_93.hex_91.Thm_QseriesFormalization_Ch10_lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime
import Theorems.hex_8c.hex_e7.Thm_QseriesFormalization_Ch10_lambdaOf_neg
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
import Theorems.hex_b8.hex_1f.Thm_QseriesFormalization_Ch10_sameWindowSign_neg_iff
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
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x y : PhiInt} (hx : PhiInt.norm x = -(p : Int))
    (hxy : sameIdeal x y)
    (c : GeometricSectorCert x) (d : GeometricSectorCert y) :
    iotaCert y d.toSectorCert = iotaCert x c.toSectorCert := by
  rcases hxy with ⟨m, negative, hy⟩
  cases negative with
  | false =>
      change y = epsZPowMul m x at hy
      subst y
      let e : GeometricSectorCert (epsZPowMul m x) := {
        lift := c.lift + m
        normalized := by
          rw [← epsZPowMul_add]
          have hsum : -(c.lift + m) + m = -c.lift := by ring
          rw [hsum]
          exact c.normalized
      }
      have hd : d.lift = c.lift + m := by
        simpa [e] using d.lift_unique e
      unfold iotaCert
      change (d.lift : ZMod 3) - lambdaOf (epsZPowMul m x) =
        (c.lift : ZMod 3) - lambdaOf x
      rw [hd, lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime hp hp10 hx]
      push_cast
      ring
  | true =>
      change y = -(epsZPowMul m x) at hy
      subst y
      let e : GeometricSectorCert (-(epsZPowMul m x)) := {
        lift := c.lift + m
        normalized := by
          rw [epsZPowMul_neg, sameWindowSign_neg_iff, ← epsZPowMul_add]
          have hsum : -(c.lift + m) + m = -c.lift := by ring
          rw [hsum]
          exact c.normalized
      }
      have hd : d.lift = c.lift + m := by
        simpa [e] using d.lift_unique e
      unfold iotaCert
      change (d.lift : ZMod 3) - lambdaOf (-(epsZPowMul m x)) =
        (c.lift : ZMod 3) - lambdaOf x
      rw [hd, lambdaOf_neg,
        lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime hp hp10 hx]
      push_cast
      ring
end QseriesFormalization.Ch10
