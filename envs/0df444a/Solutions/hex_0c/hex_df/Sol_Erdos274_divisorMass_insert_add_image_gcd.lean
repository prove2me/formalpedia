-- Prove2me | solution 1 for Erdos274.divisorMass_insert_add_image_gcd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:29.003255+00:00
-- url     : https://prove2.me/submissions/ad010c4e-67ad-49b9-80ec-17486fff2901

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_ec.hex_4f.Thm_Erdos274_mass_union_add_mass_inter
public import Theorems.hex_9b.hex_02.Thm_Erdos274_divisors_inter_divisorClosure
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {m : ℕ} (hm : m ≠ 0)
    {R : Finset ℕ} (hR : ∀ r ∈ R, r ≠ 0) :
    divisorMass (insert m R) + divisorMass (R.image (Nat.gcd m)) =
      m + divisorMass R := by
  classical
  have hclos : divisorClosure (insert m R) = m.divisors ∪ divisorClosure R := by
    simp [divisorClosure, Finset.biUnion_insert]
  have hGauss : mass m.divisors = m := by
    simpa [divisorMass] using divisorMass_singleton m
  simp only [divisorMass]
  rw [hclos, ← divisors_inter_divisorClosure hm hR]
  have h := mass_union_add_mass_inter m.divisors (divisorClosure R)
  omega
end Erdos274
