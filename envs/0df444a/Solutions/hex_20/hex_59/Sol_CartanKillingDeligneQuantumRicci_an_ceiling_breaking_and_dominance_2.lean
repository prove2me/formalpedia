-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.an_ceiling_breaking_and_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:32:24.443476+00:00
-- url     : https://prove2.me/submissions/32ff61cd-3a35-4e58-994b-592c8fe53e04

import Theorems.hex_85.hex_d3.Thm_CartanKillingDeligneQuantumRicci_mul_ge_mul_of_ge

open CartanKillingDeligneQuantumRicci

theorem solution (n : Int) (hn : n ≥ 2) :
    let V := n * (n + 1)
    (n - 2) * V < (n - 2) * V + 4 ∧
    (n - 2) * V + 4 < (3 * n - 4) * V ∧
    (3 * n - 4) * V < 3 * n * V ∧
    n - 2 < 5 * n - 6 ∧
    (n - 2 = 0 ↔ n = 2) := by
  dsimp only
  have hV : n * (n + 1) ≥ 6 := mul_ge_mul_of_ge hn (by omega : n + 1 ≥ 3) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have h1 : (2 * n - 2) * (n * (n + 1)) ≥ 2 * 6 :=
      mul_ge_mul_of_ge (by omega : 2 * n - 2 ≥ 2) hV (by omega) (by omega)
    have heq : (3 * n - 4) * (n * (n + 1)) - (n - 2) * (n * (n + 1)) = (2 * n - 2) * (n * (n + 1)) := by grind
    omega
  · have heq : 3 * n * (n * (n + 1)) - (3 * n - 4) * (n * (n + 1)) = 4 * (n * (n + 1)) := by grind
    omega
  · omega
  · omega
