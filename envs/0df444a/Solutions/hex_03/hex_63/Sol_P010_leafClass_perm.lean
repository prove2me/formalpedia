-- Prove2me | solution 1 for P010.leafClass_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T19:52:24.779177+00:00
-- url     : https://prove2.me/submissions/5c11f5d4-8a22-414c-9416-6990dda3e256

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
public import Theorems.hex_c4.hex_5b.Thm_P010_mem_middlePrimes
public import Theorems.hex_4b.hex_dc.Thm_P010_leaf_prime_class_eq
public import Theorems.hex_bf.hex_d7.Thm_Nat_Prime_maxPrimeFac_eq_self
public import Theorems.hex_6c.hex_13.Thm_Nat_maxPrimeFac_eq_self_iff
public import Theorems.hex_cc.hex_b7.Thm_Nat_maxPrimeFac_one
public import Theorems.hex_63.hex_52.Thm_Nat_maxPrimeFac_pow
public import Theorems.hex_b7.hex_a4.Thm_Nat_maxPrimeFac_zero
public import Theorems.hex_30.hex_4d.Thm_Nat_one_le_maxPrimeFac_iff
public import Theorems.hex_62.hex_fc.Thm_Nat_one_lt_maxPrimeFac_iff
attribute [local simp] Nat.Prime.maxPrimeFac_eq_self
attribute [local simp] Nat.maxPrimeFac_eq_self_iff
attribute [local simp] Nat.maxPrimeFac_one
attribute [local simp] Nat.maxPrimeFac_pow
attribute [local simp] Nat.maxPrimeFac_zero
attribute [local simp] Nat.one_le_maxPrimeFac_iff
attribute [local simp] Nat.one_lt_maxPrimeFac_iff



set_option autoImplicit true
@[expose] public section
public section
open P010
namespace P010
theorem _root_.solution (n p : ℕ) (hp : p ∈ middlePrimes n) :
    ([p, 2 * p] : List ℕ).Perm (primeClass n p).toList := by
  obtain ⟨hpp, hthird, hhalf⟩ := mem_middlePrimes.mp hp
  have hclass := leaf_prime_class_eq n p hpp hthird hhalf
  have hneq : p ≠ 2 * p := by
    have := hpp.two_le
    omega
  apply List.perm_of_nodup_nodup_toFinset_eq
    (by simp [hneq]) (Finset.nodup_toList _)
  simp [hclass]
end P010
