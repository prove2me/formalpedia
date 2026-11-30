-- Prove2me | solution 1 for PalomarQseriesPrimeCoefficients.prime_BCoeff_complete_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:38:30.192985+00:00
-- url     : https://prove2.me/submissions/bb79b23a-ef70-4fd4-8657-5f06bb90bd8e

import Definitions.hex_fa.hex_35.Def_PalomarQseriesPrimeCoefficients_Public
import Definitions.hex_a4.hex_b2.Def_PalomarQseriesPrimeCoefficients
import Definitions.hex_9a.hex_53.Def_PalomarQseriesPrimeCoefficients_Solution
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
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_bc.hex_6d.Thm_QseriesFormalization_Ch10_detPhi_neg_right
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_4e.hex_9f.Thm_QseriesFormalization_Ch10_exists_geometricSectorCert
import Theorems.hex_da.hex_4b.Thm_QseriesFormalization_Ch10_exists_negNormPrimeGenerator
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_d9.hex_81.Thm_QseriesFormalization_Ch10_prime_BCoeff_four_values_unconditional
import Theorems.hex_28.hex_71.Thm_QseriesFormalization_Ch10_prime_BCoeff_natAbs_eq_two_iff_iota_one_unconditional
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


section
namespace PalomarQseriesPrimeCoefficients
noncomputable section
private theorem BCoeff_eq_internal (N : Nat) :
    BCoeff N = QseriesFormalization.Ch10.BCoeff N := by
  rfl
private theorem norm_eq_internal (x : PhiInt) :
    PhiInt.norm x = QseriesFormalization.Ch10.PhiInt.norm (toInternalPhi x) := by
  rfl
private theorem iotaCert_eq_internal {x : PhiInt}
    (c : GeometricSectorCert x) :
    iotaCert x c.toSectorCert =
      QseriesFormalization.Ch10.iotaCert (toInternalPhi x)
        (toInternalGeometric c).toSectorCert := by
  rfl
private theorem prime_BCoeff_iota_for_public_generator
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
      iotaCert x c.toSectorCert = 1 := by
  have hnormInternal :
      QseriesFormalization.Ch10.PhiInt.norm (toInternalPhi x) =
        -(p : Int) := by
    simpa only [← norm_eq_internal] using hnorm
  simpa only [BCoeff_eq_internal, iotaCert_eq_internal] using
    QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one_unconditional
      hp hp10 hnormInternal (toInternalGeometric c)
end
end PalomarQseriesPrimeCoefficients
end

set_option autoImplicit true
open PalomarQseriesPrimeCoefficients
noncomputable section
namespace PalomarQseriesPrimeCoefficients
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    BCoeff ((p - 1) / 10) ∈ ({-2, -1, 1, 2} : Set Int) ∧
    (∃ x : PhiInt, PhiInt.norm x = -(p : Int)) ∧
    ∀ {x : PhiInt}, PhiInt.norm x = -(p : Int) →
      Nonempty (GeometricSectorCert x) ∧
      ∀ c : GeometricSectorCert x,
        (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
          iotaCert x c.toSectorCert = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [BCoeff_eq_internal] using
      QseriesFormalization.Ch10.prime_BCoeff_four_values_unconditional hp hp10
  · rcases QseriesFormalization.Ch10.exists_negNormPrimeGenerator hp hp10 with
      ⟨x, hnorm⟩
    refine ⟨fromInternalPhi x, ?_⟩
    simpa only [norm_eq_internal, toInternal_fromInternal] using hnorm
  · intro x hnorm
    have hnormInternal :
        QseriesFormalization.Ch10.PhiInt.norm (toInternalPhi x) =
          -(p : Int) := by
      simpa only [← norm_eq_internal] using hnorm
    rcases QseriesFormalization.Ch10.exists_geometricSectorCert
        hp hp10 hnormInternal with ⟨cInternal⟩
    refine ⟨⟨fromInternalGeometric cInternal⟩, ?_⟩
    intro c
    exact prime_BCoeff_iota_for_public_generator hp hp10 hnorm c
end PalomarQseriesPrimeCoefficients
