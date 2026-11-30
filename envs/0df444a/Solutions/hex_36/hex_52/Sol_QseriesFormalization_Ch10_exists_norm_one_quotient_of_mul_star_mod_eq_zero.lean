-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_norm_one_quotient_of_mul_star_mod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:50:24.902902+00:00
-- url     : https://prove2.me/submissions/cfed0da4-4ac1-46e0-b1ad-b48ea9302986

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
import Theorems.hex_a4.hex_83.Thm_QseriesFormalization_Ch10_PhiInt_intCast_b
import Theorems.hex_17.hex_44.Thm_QseriesFormalization_Ch10_PhiInt_intCast_mul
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
import Theorems.hex_2a.hex_f9.Thm_QseriesFormalization_Ch10_PhiInt_star_mul_eq_norm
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
    {p : Nat} (hp : Nat.Prime p) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int))
    (hmod : (((y * PhiInt.star x).a : Int) : ZMod p) = 0 ∧
      (((y * PhiInt.star x).b : Int) : ZMod p) = 0) :
    ∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * x := by
  have hp_pos : 0 < (p : Int) := by exact_mod_cast hp.pos
  have hpa : (p : Int) ∣ (y * PhiInt.star x).a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (y * PhiInt.star x).a p).mp hmod.1
  have hpb : (p : Int) ∣ (y * PhiInt.star x).b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (y * PhiInt.star x).b p).mp hmod.2
  rcases hpa with ⟨ua, hua⟩
  rcases hpb with ⟨ub, hub⟩
  let q : PhiInt := ⟨ua, ub⟩
  let u : PhiInt := -q
  have hw : y * PhiInt.star x = ((p : Int) : PhiInt) * q := by
    rw [PhiInt.intCast_mul]
    ext
    · simpa [q] using hua
    · simpa [q] using hub
  have hp_cast_ne : (((p : Int) : PhiInt)) ≠ 0 := by
    intro hzero
    have := congrArg PhiInt.a hzero
    change (p : Int) = 0 at this
    have hp_ne : (p : Int) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact hp_ne this
  have hyux : y = u * x := by
    apply (mul_left_cancel₀ hp_cast_ne)
    rw [mul_comm ((p : Int) : PhiInt) y]
    calc
      y * ((p : Int) : PhiInt) =
          -(y * (PhiInt.star x * x)) := by
            rw [PhiInt.star_mul_eq_norm, hxnorm]
            ext <;> simp only [PhiInt.mul_a, PhiInt.mul_b,
              PhiInt.intCast_a, PhiInt.intCast_b, PhiInt.neg_a,
              PhiInt.neg_b] <;> ring
      _ = -((y * PhiInt.star x) * x) := by ring
      _ = -((((p : Int) : PhiInt) * q) * x) := by rw [hw]
      _ = ((p : Int) : PhiInt) * (u * x) := by simp [u]; ring
  have hunorm : PhiInt.norm u = 1 := by
    have hnorm_mul := PhiInt.norm_mul u x
    rw [← hyux, hynorm, hxnorm] at hnorm_mul
    nlinarith
  exact ⟨u, hunorm, hyux⟩
end QseriesFormalization.Ch10
