-- Prove2me | Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
-- name    : QseriesFormalization_Ch10_PrimeFiniteAtoms
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:40:04.758731+00:00
-- url     : https://prove2.me/theorems/f1c5bb19-0bca-5b5d-9f46-7536b8292a46
-- title:
--   Ch10 Prime Finite Atoms
-- statement:
--   Definitions and structural lemmas for Ch10 Prime Finite Atoms, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Theorems.hex_fa.hex_66.Thm_QseriesFormalization_Ch10_A_bound_k
import Theorems.hex_80.hex_2c.Thm_QseriesFormalization_Ch10_A_bound_r
import Theorems.hex_31.hex_c4.Thm_QseriesFormalization_Ch10_D_bound_k
import Theorems.hex_0b.hex_9c.Thm_QseriesFormalization_Ch10_D_bound_r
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
abbrev PrimeFinAtom (N : Nat) :=
  (↑(AAtoms N)) ⊕ (↑(DAtoms N))
namespace PrimeFinAtom
def kr {N : Nat} : PrimeFinAtom N → Int × Int
  | .inl q => ((q.1.1 : Int), (q.1.2 : Int))
  | .inr q => (-((q.1.1 : Int) + 1), -((q.1.2 : Int) + 1))
def beta {N : Nat} (a : PrimeFinAtom N) : PhiInt :=
  Ch10.beta a.kr.1 a.kr.2
def weight {N : Nat} : PrimeFinAtom N → Int
  | .inl q => AAtomWeight q.1
  | .inr q => DAtomWeight q.1
@[simp] theorem card_eq_atomCount (N : Nat) :
    Fintype.card (PrimeFinAtom N) = atomCount N := by
  simp [PrimeFinAtom, atomCount]
def packConeAtom {N : Nat} (k r : Int)
    (hc : InCones k r) (hE : E k r = (N : Int)) : PrimeFinAtom N := by
  by_cases hA : InACone k r
  · let kn := Int.toNat k
    let rn := Int.toNat r
    have hk0 : 0 ≤ k := hA.1
    have hr0 : 0 ≤ r := hA.2
    have hkcast : (kn : Int) = k := by
      simp [kn, Int.toNat_of_nonneg hk0]
    have hrcast : (rn : Int) = r := by
      simp [rn, Int.toNat_of_nonneg hr0]
    have hklt : kn < N + 1 := by
      have hbound := A_bound_k k r hk0 hr0 hE
      have hcast : (kn : Int) < ((N + 1 : Nat) : Int) := by
        rw [hkcast]
        push_cast
        omega
      exact_mod_cast hcast
    have hrlt : rn < 2 * N + 2 := by
      have hbound := A_bound_r k r hk0 hr0 hE
      have hcast : (rn : Int) < ((2 * N + 2 : Nat) : Int) := by
        rw [hrcast]
        push_cast
        omega
      exact_mod_cast hcast
    refine Sum.inl ⟨(kn, rn), ?_⟩
    simp only [AAtoms, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨⟨hklt, hrlt⟩, by simpa [hkcast, hrcast] using hE⟩
  · have hD : InDCone k r := hc.resolve_left hA
    have hkneg : k < 0 := hD.1
    have hrneg : r < 0 := hD.2
    let m := Int.toNat (-k - 1)
    let s := Int.toNat (-r - 1)
    have hm0 : 0 ≤ -k - 1 := by omega
    have hs0 : 0 ≤ -r - 1 := by omega
    have hmcast : (m : Int) = -k - 1 := by
      dsimp only [m]
      exact Int.toNat_of_nonneg hm0
    have hscast : (s : Int) = -r - 1 := by
      dsimp only [s]
      exact Int.toNat_of_nonneg hs0
    have hkform : k = -((m : Int) + 1) := by omega
    have hrform : r = -((s : Int) + 1) := by omega
    have hmlt : m < N + 1 := by
      have hbound := D_bound_k k r hkneg hrneg hE
      have hcast : (m : Int) < ((N + 1 : Nat) : Int) := by
        rw [hmcast]
        push_cast
        omega
      exact_mod_cast hcast
    have hslt : s < 2 * N + 2 := by
      have hbound := D_bound_r k r hkneg hrneg hE
      have hcast : (s : Int) < ((2 * N + 2 : Nat) : Int) := by
        rw [hscast]
        push_cast
        omega
      exact_mod_cast hcast
    refine Sum.inr ⟨(m, s), ?_⟩
    simp only [DAtoms, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨⟨hmlt, hslt⟩, by simpa [hkform, hrform] using hE⟩
end PrimeFinAtom
end Ch10
end QseriesFormalization


