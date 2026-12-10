-- Prove2me | solution 1 for HypergraphBlowupCore.link_density_pigeonhole_any_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:16:12.109525+00:00
-- url     : https://prove2.me/submissions/c49a06f3-6e5f-46f5-a3c7-bc5c5f384b4b

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem solution : ∀ (n : Nat) (_hn : 0 < n) (w : Fin n → Nat) (T : Nat),
    n * T ≤ sumNat n w → ∃ i : Fin n, T ≤ w i
  | 0, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, w, T, hsum => by
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    simp only [sumNat] at hsum
    omega
  | m + 2, _, w, T, hsum => by
    by_cases hlast : T ≤ w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    · exact ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, hlast⟩
    · have hsum_split : sumNat (m + 2) w = sumNat (m + 1) (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      have hrest : (m + 1) * T ≤ sumNat (m + 1) (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        have hmul : (m + 2) * T = (m + 1) * T + T := Nat.succ_mul (m + 1) T
        omega
      rcases solution (m + 1) (Nat.succ_pos m)
        (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) T hrest with ⟨j, hj⟩
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
