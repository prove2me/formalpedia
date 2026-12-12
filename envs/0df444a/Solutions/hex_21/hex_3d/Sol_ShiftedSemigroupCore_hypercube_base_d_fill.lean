-- Prove2me | solution 1 for ShiftedSemigroupCore.hypercube_base_d_fill
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:03:40.442925+00:00
-- url     : https://prove2.me/submissions/c843774a-c97e-4f9d-a4a0-9c19a8547f2d

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 2 ≤ d) : ∀ m x : Nat,
    x < d ^ m → InHypercubeSum m d (d - 1) x := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    exact ⟨fun _ => 0, fun _ h => by omega, by simp⟩
  | succ m ih =>
    intro x hx
    let q := x / d ^ m
    let r := x % d ^ m
    have hpow_pos : 0 < d ^ m := Nat.pow_pos (by omega)
    have hr_lt : r < d ^ m := Nat.mod_lt x hpow_pos
    have hq_le : q ≤ d - 1 := by
      have hlt : q < d := by
        rw [Nat.pow_succ] at hx
        exact Nat.div_lt_of_lt_mul hx
      omega
    have hx_decomp : r + q * d ^ m = x := by
      dsimp only [q, r]
      have h := Nat.div_add_mod x (d ^ m)
      rw [Nat.mul_comm] at h
      omega
    rcases ih r hr_lt with ⟨cr, hcr_le, hcr_sum⟩
    let c : Nat → Nat := fun j => if j = m then q else cr j
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      dsimp [c]
      split
      · exact hq_le
      · exact hcr_le j (by omega)
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcong : ∀ (k : Nat), k ≤ m →
          (List.range k).foldl (fun acc j => acc + c j * d ^ j) 0 =
          (List.range k).foldl (fun acc j => acc + cr j * d ^ j) 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [ihk (by omega)]
          have hne : k ≠ m := by omega
          simp [c, hne]
      rw [hcong m (Nat.le_refl m), hcr_sum]
      simp [c, hx_decomp]
