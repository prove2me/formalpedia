-- Prove2me | solution 1 for BoundedPrimeGap.bounded_prime_gap_186
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T12:42:01.066831+00:00
-- url     : https://prove2.me/submissions/375f4a36-733b-4790-a38d-928f4c8b2e59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_c8.hex_10.Thm_PrimeGap186_infinite_two_prime_translates_admissibleTuple

open PrimeGap186

/--
The goal reduces to the DHL[40,2] milestone. For any lower bound N, pick n > N with at least two
shifts h in the admissible tuple making n+h prime. Two such shifts differ by at most the tuple
diameter 186, so the smaller shifted prime p = n+h1 has a larger prime neighbour q = n+h2 <= p+186;
and p >= n > N. Hence the goal set is infinite.
-/
theorem solution :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 186}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hnmem, hNn⟩ :=
    PrimeGap186.infinite_two_prime_translates_admissibleTuple.exists_gt N
  have hncard : 2 ≤ (PrimeGap186.admissibleTuple.filter (fun h => (n + h).Prime)).card := by
    simpa using hnmem
  have hlt : 1 < (PrimeGap186.admissibleTuple.filter (fun h => (n + h).Prime)).card := by omega
  rcases (Finset.one_lt_card.mp hlt) with ⟨h1, hh1, h2, hh2, hne⟩
  have hh1' := Finset.mem_filter.mp hh1
  have hh2' := Finset.mem_filter.mp hh2
  have hp1 : Nat.Prime (n + h1) := hh1'.2
  have hp2 : Nat.Prime (n + h2) := hh2'.2
  have hmem1 : h1 ∈ PrimeGap186.admissibleTuple := hh1'.1
  have hmem2 : h2 ∈ PrimeGap186.admissibleTuple := hh2'.1
  have hle1 : h1 ≤ 186 := by
    norm_num [PrimeGap186.admissibleTuple] at hmem1 ⊢
    omega
  have hle2 : h2 ≤ 186 := by
    norm_num [PrimeGap186.admissibleTuple] at hmem2 ⊢
    omega
  rcases lt_or_gt_of_ne hne with h12 | h21
  · refine ⟨n + h1, ?_, ?_⟩
    · exact ⟨hp1, n + h2, hp2, Nat.add_lt_add_left h12 n, by omega⟩
    · omega
  · refine ⟨n + h2, ?_, ?_⟩
    · exact ⟨hp2, n + h1, hp1, Nat.add_lt_add_left h21 n, by omega⟩
    · omega
