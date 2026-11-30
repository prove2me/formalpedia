-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_one_eq_sign_epsUnit_zpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:48.368185+00:00
-- url     : https://prove2.me/submissions/e1860066-2716-4321-962c-60efeeb68ba0

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_c5.hex_ba.Thm_QseriesFormalization_Ch10_epsInvMul_eq_mul
import Theorems.hex_98.hex_f2.Thm_QseriesFormalization_Ch10_epsMul_epsInvMul
import Theorems.hex_48.hex_f3.Thm_QseriesFormalization_Ch10_epsInvMul_epsMul
import Theorems.hex_21.hex_65.Thm_QseriesFormalization_Ch10_norm_epsMul
import Theorems.hex_6a.hex_76.Thm_QseriesFormalization_Ch10_norm_epsInvMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_4e.hex_3c.Thm_QseriesFormalization_Ch10_trace_sq_sub_five_b_sq
import Theorems.hex_6a.hex_cf.Thm_QseriesFormalization_Ch10_epsUnit_mul_zpow_val
import Theorems.hex_77.hex_cb.Thm_QseriesFormalization_Ch10_epsUnit_inv_mul_zpow_val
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
import Theorems.hex_e3.hex_ad.Thm_QseriesFormalization_Ch10_PhiInt_norm_neg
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
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta


attribute [local simp] QseriesFormalization.Ch10.epsUnit_val
attribute [local simp] QseriesFormalization.Ch10.epsUnit_inv_val
attribute [local simp] QseriesFormalization.Ch10.norm_epsNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsInvNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul
section
namespace QseriesFormalization
namespace Ch10
private theorem norm_one_signed_epsUnit_zpow_of_b_nonneg :
    ∀ n : Nat, ∀ u : PhiInt, u.b.natAbs = n → 0 ≤ u.b →
      PhiInt.norm u = 1 →
      ∃ m : Int,
        u = ((epsUnit ^ m : PhiIntˣ) : PhiInt) ∨
          u = -((epsUnit ^ m : PhiIntˣ) : PhiInt) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro u hbabs hb_nonneg hunorm
      by_cases hbzero : u.b = 0
      · have ha_sq : u.a ^ 2 = 1 := by
          simpa [PhiInt.norm, hbzero] using hunorm
        by_cases ha_nonneg : 0 ≤ u.a
        · have ha : u.a = 1 := by nlinarith
          refine ⟨0, Or.inl ?_⟩
          ext
          · simp [ha]
          · simp [hbzero]
        · have ha : u.a = -1 := by
            have ha_neg : u.a < 0 := lt_of_not_ge ha_nonneg
            nlinarith
          refine ⟨0, Or.inr ?_⟩
          ext
          · simp [ha]
          · simp [hbzero]
      · have hb_pos : 0 < u.b := lt_of_le_of_ne hb_nonneg (Ne.symm hbzero)
        have hpell := trace_sq_sub_five_b_sq u
        rw [hunorm] at hpell
        have htrace_ne : Tr u ≠ 0 := by
          intro hzero
          rw [hzero] at hpell
          nlinarith [sq_pos_of_pos hb_pos]
        rcases lt_or_gt_of_ne htrace_ne with htrace_neg | htrace_pos
        · have htwo : 2 * u.b < -(Tr u) := by
            by_contra h
            have hle : -(Tr u) ≤ 2 * u.b := by omega
            have hprod :
                0 ≤ (2 * u.b - (-(Tr u))) * (2 * u.b + (-(Tr u))) :=
              mul_nonneg (by omega) (by omega)
            nlinarith [sq_pos_of_pos hb_pos]
          have hthree : -(Tr u) ≤ 3 * u.b := by
            by_contra h
            have hgt : 3 * u.b < -(Tr u) := by omega
            have hprod :
                0 < ((-(Tr u)) - 3 * u.b) * ((-(Tr u)) + 3 * u.b) :=
              mul_pos (by omega) (by omega)
            have hb_sq_ge : 1 ≤ u.b ^ 2 := by nlinarith
            nlinarith
          let v := epsMul u
          have hvb_nonneg : 0 ≤ v.b := by
            simp only [v, epsMul]
            simp only [Tr] at htrace_neg htwo hthree
            omega
          have hvb_lt : v.b < u.b := by
            simp only [v, epsMul]
            simp only [Tr] at htrace_neg htwo hthree
            omega
          have hvabs_lt : v.b.natAbs < n := by
            rw [← hbabs]
            have hv_cast : (v.b.natAbs : Int) = v.b := by
              rw [Int.natCast_natAbs, abs_of_nonneg hvb_nonneg]
            have hu_cast : (u.b.natAbs : Int) = u.b := by
              rw [Int.natCast_natAbs, abs_of_nonneg hb_nonneg]
            exact_mod_cast (show (v.b.natAbs : Int) < (u.b.natAbs : Int) by omega)
          have hvnorm : PhiInt.norm v = 1 := by
            simpa [v] using (norm_epsMul u).trans hunorm
          rcases ih v.b.natAbs hvabs_lt v rfl hvb_nonneg hvnorm with
            ⟨m, hm | hm⟩
          · refine ⟨m - 1, Or.inl ?_⟩
            calc
              u = epsInvMul v := by simp [v, epsInvMul_epsMul]
              _ = PhiInt.epsInv * v := epsInvMul_eq_mul v
              _ = PhiInt.epsInv * ((epsUnit ^ m : PhiIntˣ) : PhiInt) := by rw [hm]
              _ = ((epsUnit ^ (m - 1) : PhiIntˣ) : PhiInt) :=
                epsUnit_inv_mul_zpow_val m
          · refine ⟨m - 1, Or.inr ?_⟩
            calc
              u = epsInvMul v := by simp [v, epsInvMul_epsMul]
              _ = PhiInt.epsInv * v := epsInvMul_eq_mul v
              _ = PhiInt.epsInv *
                    (-((epsUnit ^ m : PhiIntˣ) : PhiInt)) := by rw [hm]
              _ = -((epsUnit ^ (m - 1) : PhiIntˣ) : PhiInt) := by
                rw [mul_neg, epsUnit_inv_mul_zpow_val]
        · have htwo : 2 * u.b < Tr u := by
            by_contra h
            have hle : Tr u ≤ 2 * u.b := by omega
            have hprod :
                0 ≤ (2 * u.b - Tr u) * (2 * u.b + Tr u) :=
              mul_nonneg (by omega) (by omega)
            nlinarith [sq_pos_of_pos hb_pos]
          have hthree : Tr u ≤ 3 * u.b := by
            by_contra h
            have hgt : 3 * u.b < Tr u := by omega
            have hprod :
                0 < (Tr u - 3 * u.b) * (Tr u + 3 * u.b) :=
              mul_pos (by omega) (by omega)
            have hb_sq_ge : 1 ≤ u.b ^ 2 := by nlinarith
            nlinarith
          let v := epsInvMul u
          have hvb_nonneg : 0 ≤ v.b := by
            simp only [v, epsInvMul]
            simp only [Tr] at htrace_pos htwo hthree
            omega
          have hvb_lt : v.b < u.b := by
            simp only [v, epsInvMul]
            simp only [Tr] at htrace_pos htwo hthree
            omega
          have hvabs_lt : v.b.natAbs < n := by
            rw [← hbabs]
            have hv_cast : (v.b.natAbs : Int) = v.b := by
              rw [Int.natCast_natAbs, abs_of_nonneg hvb_nonneg]
            have hu_cast : (u.b.natAbs : Int) = u.b := by
              rw [Int.natCast_natAbs, abs_of_nonneg hb_nonneg]
            exact_mod_cast (show (v.b.natAbs : Int) < (u.b.natAbs : Int) by omega)
          have hvnorm : PhiInt.norm v = 1 := by
            simpa [v] using (norm_epsInvMul u).trans hunorm
          rcases ih v.b.natAbs hvabs_lt v rfl hvb_nonneg hvnorm with
            ⟨m, hm | hm⟩
          · refine ⟨m + 1, Or.inl ?_⟩
            calc
              u = epsMul v := by simp [v, epsMul_epsInvMul]
              _ = PhiInt.eps * v := epsMul_eq_mul v
              _ = PhiInt.eps * ((epsUnit ^ m : PhiIntˣ) : PhiInt) := by rw [hm]
              _ = ((epsUnit ^ (m + 1) : PhiIntˣ) : PhiInt) :=
                epsUnit_mul_zpow_val m
          · refine ⟨m + 1, Or.inr ?_⟩
            calc
              u = epsMul v := by simp [v, epsMul_epsInvMul]
              _ = PhiInt.eps * v := epsMul_eq_mul v
              _ = PhiInt.eps *
                    (-((epsUnit ^ m : PhiIntˣ) : PhiInt)) := by rw [hm]
              _ = -((epsUnit ^ (m + 1) : PhiIntˣ) : PhiInt) := by
                rw [mul_neg, epsUnit_mul_zpow_val]
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (u : PhiInt)
    (hu : PhiInt.norm u = 1) :
    ∃ m : Int,
      u = ((epsUnit ^ m : PhiIntˣ) : PhiInt) ∨
        u = -((epsUnit ^ m : PhiIntˣ) : PhiInt) := by
  by_cases hb : 0 ≤ u.b
  · exact norm_one_signed_epsUnit_zpow_of_b_nonneg u.b.natAbs u rfl hb hu
  · have hneg_b : 0 ≤ (-u).b := by simp; omega
    have hneg_norm : PhiInt.norm (-u) = 1 := by rw [PhiInt.norm_neg, hu]
    rcases norm_one_signed_epsUnit_zpow_of_b_nonneg
      (-u).b.natAbs (-u) rfl hneg_b hneg_norm with ⟨m, hm | hm⟩
    · exact ⟨m, Or.inr (by simpa using congrArg Neg.neg hm)⟩
    · exact ⟨m, Or.inl (by simpa using congrArg Neg.neg hm)⟩
end QseriesFormalization.Ch10
