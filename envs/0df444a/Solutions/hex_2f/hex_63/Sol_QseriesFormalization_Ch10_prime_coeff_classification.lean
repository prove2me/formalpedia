-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_coeff_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:34.161891+00:00
-- url     : https://prove2.me/submissions/1e78324f-a1d9-498e-8b01-69f90e4ba490

import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Theorems.hex_0f.hex_1c.Thm_QseriesFormalization_Ch10_BCoeff_eq_signed_atom_count
import Theorems.hex_68.hex_0f.Thm_QseriesFormalization_Ch10_AAtomWeight_eq_one_or_neg_one
import Theorems.hex_5a.hex_d3.Thm_QseriesFormalization_Ch10_DAtomWeight_eq_one_or_neg_one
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
import Theorems.hex_00.hex_d4.Thm_QseriesFormalization_Ch10_splitPrimeCert_at_least_one_contributes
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
theorem _root_.solution {p : Nat} (sp : SplitPrimeCert p)
    (c : SectorCert sp.π) (atoms : PrimeAtomCertificate sp c) :
    BCoeff ((p - 1) / 10) ∈ ({-2, -1, 1, 2} : Set Int) := by
  have hcontrib := splitPrimeCert_at_least_one_contributes sp c
  have hpos : 0 < atomCount ((p - 1) / 10) := by
    rcases hcontrib with hleft | hright
    · exact atoms.atom_of_left_contributes hleft
    · exact atoms.atom_of_right_contributes hright
  have hcoeff := BCoeff_eq_signed_atom_count ((p - 1) / 10) atoms.sign
    atoms.all_A atoms.all_D
  have hle := atoms.one_atom_bound
  have hnonempty :
      (AAtoms ((p - 1) / 10)).Nonempty ∨
        (DAtoms ((p - 1) / 10)).Nonempty := by
    by_cases hA : (AAtoms ((p - 1) / 10)).Nonempty
    · exact Or.inl hA
    · right
      by_contra hD
      have hA0 : AAtoms ((p - 1) / 10) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hA
      have hD0 : DAtoms ((p - 1) / 10) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hD
      simp [atomCount, hA0, hD0] at hpos
  have hsign : atoms.sign = 1 ∨ atoms.sign = -1 := by
    rcases hnonempty with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hqsign := atoms.all_A q hq
      rcases AAtomWeight_eq_one_or_neg_one q with h | h
      · left; omega
      · right; omega
    · have hqsign := atoms.all_D q hq
      rcases DAtomWeight_eq_one_or_neg_one q with h | h
      · left; omega
      · right; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hsign with hs | hs
  · rw [hs] at hcoeff
    omega
  · rw [hs] at hcoeff
    omega
end QseriesFormalization.Ch10
