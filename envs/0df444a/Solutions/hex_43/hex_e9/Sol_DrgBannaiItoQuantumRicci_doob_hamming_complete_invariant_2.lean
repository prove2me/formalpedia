-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.doob_hamming_complete_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:28:54.044778+00:00
-- url     : https://prove2.me/submissions/76c05b68-f163-46b8-9c4a-3edcfabbc536

theorem solution (d v : Int) (_hd : d ≥ 2) (hv : v ≥ 16) :
    let k := 3 * d
    let a1 := (2 : Int)
    let c2 := (2 : Int)
    let f8 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f8 1 = 8 ∧ f8 2 = 12 ∧ f8 (-1) = 24 ∧ f8 (-2) = 44 ∧
    (a1 * v + 4) * c2 < f8 1 * v := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  have heq : (4 * (1 * 1 - 2 * 1) + (2 * (3 * d) + 2) * 2 - 4 * (3 * d) + 4 * 2) * v - (2 * v + 4) * 2
             = 4 * v - 8 := by grind
  omega
