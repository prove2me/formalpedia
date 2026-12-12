-- Prove2me | solution 1 for ShiftedSemigroupCore.zero_sum_sublist_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:02:39.642239+00:00
-- url     : https://prove2.me/submissions/2834b3e2-9992-4e00-9143-36734c42244d

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_cd.hex_5b.Thm_ShiftedSemigroupCore_listSum_append
import Theorems.hex_b5.hex_a7.Thm_ShiftedSemigroupCore_listSum_le_mul_pred
import Theorems.hex_64.hex_a7.Thm_ShiftedSemigroupCore_listSum_pos
import Theorems.hex_2e.hex_09.Thm_ShiftedSemigroupCore_mod_add_cancel
import Theorems.hex_18.hex_aa.Thm_ShiftedSemigroupCore_pigeonhole_nat
import Theorems.hex_3b.hex_7e.Thm_ShiftedSemigroupCore_take_split_mid

open ShiftedSemigroupCore

theorem solution {c : Nat} (hc : 2 ≤ c) (xs : List Nat)
    (hlen : c ≤ xs.length) (hb : ∀ b ∈ xs, 1 ≤ b ∧ b ≤ c - 1) :
    ∃ (pre mid suf : List Nat) (m : Nat),
      xs = pre ++ mid ++ suf ∧
      mid ≠ [] ∧
      listSum mid = m * c ∧
      1 ≤ m ∧
      m < mid.length := by
  let pref : Nat → Nat := fun i => listSum (xs.take i) % c
  have hpref_lt : ∀ i, i ≤ c → pref i < c := fun i _ => Nat.mod_lt _ (by omega)
  rcases pigeonhole_nat c pref hpref_lt with ⟨i, j, hij, hjc, hmod⟩
  let pre := xs.take i
  let mid := (xs.drop i).take (j - i)
  let suf := xs.drop j
  have htake_j : xs.take j = pre ++ mid := take_split_mid xs i j (by omega) (by omega)
  have hxs_eq : xs = pre ++ mid ++ suf := by
    rw [← htake_j]
    exact (List.take_append_drop j xs).symm
  have hmid_len : mid.length = j - i := by
    have hdrop_len : (xs.drop i).length = xs.length - i := List.length_drop
    exact List.length_take_of_le (by omega)
  have hmid_ne : mid ≠ [] := by
    intro hnil
    rw [hnil] at hmid_len
    simp at hmid_len
    omega
  have hsum_j : listSum (xs.take j) = listSum pre + listSum mid := by
    rw [htake_j, listSum_append]
  have hmid_mod : listSum mid % c = 0 := by
    dsimp [pref] at hmod
    have h1 : (listSum pre + listSum mid) % c = listSum pre % c := by
      rw [← hsum_j]
      exact hmod.symm
    exact mod_add_cancel (by omega) h1
  let m := listSum mid / c
  have hmid_eq : listSum mid = m * c := by
    have hdm := Nat.div_add_mod (listSum mid) c
    rw [hmid_mod, Nat.add_zero] at hdm
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hmid_mem : ∀ b ∈ mid, 1 ≤ b ∧ b ≤ c - 1 := by
    intro b hbm
    have hbin : b ∈ xs := by
      rw [hxs_eq]
      simp [hbm]
    exact hb b hbin
  have hmid_pos : 1 ≤ listSum mid := listSum_pos hmid_ne (fun b h => (hmid_mem b h).1)
  have hmid_ub : listSum mid ≤ mid.length * (c - 1) :=
    listSum_le_mul_pred mid (fun b h => (hmid_mem b h).2)
  have hm_pos : 1 ≤ m := by
    cases Nat.eq_zero_or_pos m with
    | inl hm0 =>
      rw [hm0, Nat.zero_mul] at hmid_eq
      omega
    | inr hpos => exact hpos
  have hm_lt : m < mid.length := by
    have hstrict : mid.length * (c - 1) < mid.length * c := by
      have hpos_len : 0 < mid.length := by omega
      have hmul_sub : mid.length * (c - 1) + mid.length = mid.length * c := by
        have h := Nat.mul_add mid.length (c - 1) 1
        have hc1 : c - 1 + 1 = c := by omega
        rw [hc1, Nat.mul_one] at h
        exact h.symm
      omega
    have hlt_mul : m * c < mid.length * c := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  exact ⟨pre, mid, suf, m, hxs_eq, hmid_ne, hmid_eq, hm_pos, hm_lt⟩
