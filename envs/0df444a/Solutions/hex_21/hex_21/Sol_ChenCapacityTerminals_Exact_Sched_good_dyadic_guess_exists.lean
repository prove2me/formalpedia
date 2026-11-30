-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.good_dyadic_guess_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:16.968885+00:00
-- url     : https://prove2.me/submissions/323daed7-aedd-4601-93f4-a19401d1a51b

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTGuess

lemma list_int (A C : Finset ℕ) (l : List Arc) (hl : ∀ e ∈ l, ∃ n : ℤ, e.capacity = n) :
    ∃ n : ℤ, (l.map fun e => if e.tail ∈ A ∧ e.head ∈ C then e.capacity else 0).sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons e l ih =>
    obtain ⟨m, hm⟩ := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    obtain ⟨k, hk⟩ := hl e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, hm]
    split_ifs
    · exact ⟨k + m, by rw [hk]; push_cast; ring⟩
    · exact ⟨m, by simp⟩

lemma list_le (A C : Finset ℕ) (l : List Arc) (hl : ∀ e ∈ l, 0 ≤ e.capacity) :
    (l.map fun e => if e.tail ∈ A ∧ e.head ∈ C then e.capacity else 0).sum ≤
      (l.map fun e => e.capacity).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    have h2 := hl e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> linarith

end CCTGuess

open CCTGuess in
theorem solution (G : Network) (hV : G.Valid) (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (r : ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S) (hpos : 0 < cut G S) :
    -- λ = f(S) is a positive integer ...
    (∃ n : ℕ, 1 ≤ n ∧ cut G S = n) ∧
    -- ... at most the total capacity, and one dyadic guess L = 2^i ≤ total capacity
    -- satisfies L ≤ λ < 2L
    cut G S ≤ (G.arcs.map fun e => e.capacity).sum ∧
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ cut G S ∧ cut G S < 2 * 2 ^ i ∧
      (2 : ℝ) ^ i ≤ (G.arcs.map fun e => e.capacity).sum := by
  obtain ⟨z, hz⟩ := list_int (G.vertices \ S) S G.arcs hZ
  have hcz : cut G S = z := hz
  have hzpos : 0 < z := by exact_mod_cast hcz ▸ hpos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, (Int.toNat_of_nonneg hzpos.le).symm⟩
  have hcn : cut G S = n := by rw [hcz, hn]; rfl
  have hn1 : 1 ≤ n := by omega
  have hle : cut G S ≤ (G.arcs.map fun e => e.capacity).sum :=
    list_le _ _ G.arcs (fun e he => (hV e he).2.2)
  refine ⟨⟨n, hn1, hcn⟩, hle, Nat.log 2 n, ?_, ?_, ?_⟩
  · rw [hcn]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  · rw [hcn]
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ] at this
    have h' : (n : ℝ) < ((2 ^ Nat.log 2 n * 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  · have : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at this
    linarith
