-- Prove2me | solution 1 for P010.primeClass_multiple_below
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T19:39:59.030341+00:00
-- url     : https://prove2.me/submissions/2f1d59d1-e85d-4e32-aa88-30ee122499ba

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
public import Theorems.hex_ef.hex_8a.Thm_P010_mem_primeClass
public import Theorems.hex_da.hex_e4.Thm_P010_primeClass_dvd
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
theorem _root_.solution (n p m k : ℕ)
    (hm : m ∈ primeClass n p) (hupper : n < k * p) :
    ∃ t : ℕ, 1 ≤ t ∧ t < k ∧ m = t * p := by
  obtain ⟨t, ht⟩ := primeClass_dvd hm
  have hpos : 2 ≤ m := (mem_primeClass.mp hm).1
  have hle : m ≤ n := (mem_primeClass.mp hm).2.1
  have htp : m = t * p := by simpa [Nat.mul_comm] using ht
  have htpos : 1 ≤ t := by
    by_contra h
    have hzero : t = 0 := by omega
    subst t
    simp at htp
    omega
  have htlt : t < k := by
    by_contra h
    have hge : k ≤ t := by omega
    have hprod : k * p ≤ t * p := Nat.mul_le_mul_right p hge
    omega
  exact ⟨t, htpos, htlt, htp⟩
end P010
