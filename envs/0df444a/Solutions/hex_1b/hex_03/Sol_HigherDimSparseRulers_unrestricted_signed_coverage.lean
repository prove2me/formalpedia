-- Prove2me | solution 1 for HigherDimSparseRulers.unrestricted_signed_coverage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:41:28.354675+00:00
-- url     : https://prove2.me/submissions/cd936dd4-e435-4547-8d23-74034d4ae1f7

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (N : Nat) (A : List Int)
    (hne : A ≠ [])
    (hcov : ∀ d : Nat, 1 ≤ d → d ≤ N → ∃ x ∈ A, ∃ y ∈ A, x - y = (d : Int)) :
    ∀ d : Int, -(N : Int) ≤ d → d ≤ (N : Int) → ∃ x ∈ A, ∃ y ∈ A, x - y = d := by
  intro d hlo hhi
  by_cases h0 : d = 0
  · subst h0
    cases A with
    | nil => contradiction
    | cons a _ => exact ⟨a, List.Mem.head _, a, List.Mem.head _, by omega⟩
  · by_cases hpos : 0 < d
    · let k := d.toNat
      have hk1 : 1 ≤ k := by omega
      have hkN : k ≤ N := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hcov k hk1 hkN
      exact ⟨x, hx, y, hy, by omega⟩
    · let k := (-d).toNat
      have hk1 : 1 ≤ k := by omega
      have hkN : k ≤ N := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hcov k hk1 hkN
      exact ⟨y, hy, x, hx, by omega⟩
