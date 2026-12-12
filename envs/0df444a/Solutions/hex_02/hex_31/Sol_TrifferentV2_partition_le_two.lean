-- Prove2me | solution 1 for TrifferentV2.partition_le_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:31:02.390547+00:00
-- url     : https://prove2.me/submissions/49ecc4f5-c602-4b90-8e0a-9eff6f4ad1cc

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (l : List Word) (f : Word → Nat)
    (hle : ∀ b ∈ l, f b ≤ 2) :
    l.countP (fun b => f b == 0) +
    l.countP (fun b => f b == 1) +
    l.countP (fun b => f b == 2) = l.length ∧
    l.countP (fun b => f b == 1) + 2 * l.countP (fun b => f b == 2) =
    sumNat l f := by
  induction l with
  | nil => simp [sumNat]
  | cons b bs ih =>
    have hb : f b ≤ 2 := hle b (by simp)
    have ih' := ih (fun x hx => hle x (by simp [hx]))
    rcases ih' with ⟨ih1, ih2⟩
    simp only [List.countP_cons, List.length_cons, sumNat]
    have hcases : f b = 0 ∨ f b = 1 ∨ f b = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; simp; omega
    · rw [h1]; simp; omega
    · rw [h2]; simp; omega
