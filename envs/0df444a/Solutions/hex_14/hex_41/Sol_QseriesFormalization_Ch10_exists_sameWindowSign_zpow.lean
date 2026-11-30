-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_sameWindowSign_zpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:20.836152+00:00
-- url     : https://prove2.me/submissions/56586ceb-8b4b-4756-a446-dba4af5df224

import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Mathlib.Tactic
import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Theorems.hex_44.hex_08.Thm_QseriesFormalization_Ch10_trace_window_norm_identity
import Theorems.hex_b8.hex_1f.Thm_QseriesFormalization_Ch10_sameWindowSign_neg_iff
import Theorems.hex_04.hex_b6.Thm_QseriesFormalization_Ch10_epsZPowMul_neg
import Theorems.hex_e1.hex_1e.Thm_QseriesFormalization_Ch10_trace_ne_zero_of_norm_eq_neg_split_prime
import Theorems.hex_5d.hex_8d.Thm_QseriesFormalization_Ch10_windowComp_ne_zero_of_norm_eq_neg_split_prime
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
import Theorems.hex_0d.hex_a2.Thm_QseriesFormalization_Ch10_Tr_epsInvMul
import Theorems.hex_27.hex_b7.Thm_QseriesFormalization_Ch10_Tr_epsMul
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_af.hex_e3.Thm_QseriesFormalization_Ch10_epsZPowMul_add
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_6a.hex_76.Thm_QseriesFormalization_Ch10_norm_epsInvMul
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_21.hex_65.Thm_QseriesFormalization_Ch10_norm_epsMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
import Theorems.hex_aa.hex_86.Thm_QseriesFormalization_Ch10_windowComp_epsInvMul
import Theorems.hex_8b.hex_d6.Thm_QseriesFormalization_Ch10_windowComp_epsMul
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


section
namespace QseriesFormalization
namespace Ch10
private theorem sectorMeasure_neg (x : PhiInt) :
    sectorMeasure (-x) = sectorMeasure x := by
  have htrace : Tr (-x) = -Tr x := by
    simp [Tr]
    ring
  have hwindow : windowComp (-x) = -windowComp x := by
    simp [windowComp]
    ring
  rw [sectorMeasure, htrace, hwindow, Int.natAbs_neg, Int.natAbs_neg]
  rfl
private theorem exists_sameWindowSign_zpow_aux
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    ∀ n : Nat, ∀ x : PhiInt, sectorMeasure x = n →
      PhiInt.norm x = -(p : Int) →
      ∃ m : Int, SameWindowSign (epsZPowMul m x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro x hmeasure hnorm
      let z : PhiInt := if 0 < Tr x then x else -x
      have hz_cases : z = x ∨ z = -x := by
        simp only [z]
        split <;> simp_all
      have htrace_x_ne := trace_ne_zero_of_norm_eq_neg_split_prime hp hp10 hnorm
      have hz_trace_pos : 0 < Tr z := by
        by_cases hpos : 0 < Tr x
        · have hz : z = x := by simp [z, hpos]
          rw [hz]
          exact hpos
        · have hneg : Tr x < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos) htrace_x_ne
          have hz : z = -x := by simp [z, hpos]
          rw [hz]
          simp only [Tr, PhiInt.neg_a, PhiInt.neg_b]
          simp only [Tr] at hneg
          omega
      have hz_norm : PhiInt.norm z = -(p : Int) := by
        rcases hz_cases with hz | hz
        · simpa [hz] using hnorm
        · rw [hz, PhiInt.norm_neg, hnorm]
      have hz_measure : sectorMeasure z = n := by
        rcases hz_cases with hz | hz
        · simpa [hz] using hmeasure
        · rw [hz, sectorMeasure_neg, hmeasure]
      have hz_window_ne :=
        windowComp_ne_zero_of_norm_eq_neg_split_prime hp hp10 hz_norm
      have hz_result : ∃ m : Int, SameWindowSign (epsZPowMul m z) := by
        rcases lt_or_gt_of_ne hz_window_ne with hz_window_neg | hz_window_pos
        · have hquad := trace_window_norm_identity z
          rw [hz_norm] at hquad
          have hp_pos : 0 < (p : Int) := by exact_mod_cast hp.pos
          have hsplit :
              2 * (-windowComp z) < Tr z ∨
                2 * Tr z < -windowComp z := by
            by_contra hnot
            push Not at hnot
            have hprod :
                0 ≤ (2 * (-windowComp z) - Tr z) *
                  (2 * Tr z - (-windowComp z)) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          rcases hsplit with hwide_trace | hwide_window
          · let v := epsInvMul z
            have hv_norm : PhiInt.norm v = -(p : Int) := by
              simpa [v] using (norm_epsInvMul z).trans hz_norm
            by_cases hv_same : SameWindowSign v
            · refine ⟨-1, ?_⟩
              change SameWindowSign (epsInvMul (epsInvNatMul 0 z))
              simpa [v, epsInvNatMul] using hv_same
            · have hv_trace_pos : 0 < Tr v := by
                rw [Tr_epsInvMul]
                omega
              have hv_window_ne :=
                windowComp_ne_zero_of_norm_eq_neg_split_prime hp hp10 hv_norm
              have hv_window_neg : windowComp v < 0 := by
                by_contra hnot
                have hv_window_pos : 0 < windowComp v :=
                  lt_of_le_of_ne (not_lt.mp hnot) hv_window_ne.symm
                exact hv_same (Or.inl ⟨hv_trace_pos, hv_window_pos⟩)
              have hv_measure_lt : sectorMeasure v < n := by
                have hv_cast : (sectorMeasure v : Int) = Tr v - windowComp v := by
                  simp [sectorMeasure, abs_of_pos hv_trace_pos,
                    abs_of_neg hv_window_neg]
                  ring
                have hz_cast : (sectorMeasure z : Int) = Tr z - windowComp z := by
                  simp [sectorMeasure, abs_of_pos hz_trace_pos,
                    abs_of_neg hz_window_neg]
                  ring
                have hcalc : (sectorMeasure v : Int) < sectorMeasure z := by
                  rw [hv_cast, hz_cast, Tr_epsInvMul, windowComp_epsInvMul]
                  omega
                rw [hz_measure] at hcalc
                exact_mod_cast hcalc
              rcases ih (sectorMeasure v) hv_measure_lt v rfl hv_norm with ⟨m, hm⟩
              refine ⟨m - 1, ?_⟩
              have hv_action : v = epsZPowMul (-1) z := by
                change v = epsInvMul (epsInvNatMul 0 z)
                simp [v, epsInvNatMul]
              have hcompose :
                  epsZPowMul (m - 1) z = epsZPowMul m v := by
                rw [sub_eq_add_neg, epsZPowMul_add, ← hv_action]
              rw [hcompose]
              exact hm
          · let v := epsMul z
            have hv_norm : PhiInt.norm v = -(p : Int) := by
              simpa [v] using (norm_epsMul z).trans hz_norm
            by_cases hv_same : SameWindowSign v
            · refine ⟨1, ?_⟩
              simpa [v, epsZPowMul, epsNatMul] using hv_same
            · have hv_window_neg : windowComp v < 0 := by
                rw [windowComp_epsMul]
                omega
              have hv_trace_ne :=
                trace_ne_zero_of_norm_eq_neg_split_prime hp hp10 hv_norm
              have hv_trace_pos : 0 < Tr v := by
                by_contra hnot
                have hv_trace_neg : Tr v < 0 :=
                  lt_of_le_of_ne (not_lt.mp hnot) hv_trace_ne
                exact hv_same (Or.inr ⟨hv_trace_neg, hv_window_neg⟩)
              have hv_measure_lt : sectorMeasure v < n := by
                have hv_cast : (sectorMeasure v : Int) = Tr v - windowComp v := by
                  simp [sectorMeasure, abs_of_pos hv_trace_pos,
                    abs_of_neg hv_window_neg]
                  ring
                have hz_cast : (sectorMeasure z : Int) = Tr z - windowComp z := by
                  simp [sectorMeasure, abs_of_pos hz_trace_pos,
                    abs_of_neg hz_window_neg]
                  ring
                have hcalc : (sectorMeasure v : Int) < sectorMeasure z := by
                  rw [hv_cast, hz_cast, Tr_epsMul, windowComp_epsMul]
                  omega
                rw [hz_measure] at hcalc
                exact_mod_cast hcalc
              rcases ih (sectorMeasure v) hv_measure_lt v rfl hv_norm with ⟨m, hm⟩
              refine ⟨m + 1, ?_⟩
              have hv_action : v = epsZPowMul 1 z := by
                simp [v, epsZPowMul, epsNatMul]
              have hcompose :
                  epsZPowMul (m + 1) z = epsZPowMul m v := by
                rw [epsZPowMul_add, ← hv_action]
              rw [hcompose]
              exact hm
        · refine ⟨0, ?_⟩
          simpa [epsZPowMul, epsNatMul, SameWindowSign] using
            (Or.inl ⟨hz_trace_pos, hz_window_pos⟩)
      rcases hz_result with ⟨m, hm⟩
      rcases hz_cases with hz | hz
      · exact ⟨m, by simpa [hz] using hm⟩
      · refine ⟨m, ?_⟩
        rw [hz, epsZPowMul_neg, sameWindowSign_neg_iff] at hm
        exact hm
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) :
    ∃ m : Int, SameWindowSign (epsZPowMul m x) :=
  exists_sameWindowSign_zpow_aux hp hp10 (sectorMeasure x) x rfl hnorm
end QseriesFormalization.Ch10
