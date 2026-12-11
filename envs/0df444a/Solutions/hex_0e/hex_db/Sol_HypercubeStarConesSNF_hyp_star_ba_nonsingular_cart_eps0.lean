-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:20:22.859103+00:00
-- url     : https://prove2.me/submissions/3001aaa5-852d-43c3-9dfa-699141eef6aa

theorem solution (d m : Nat) (hd : 2 ≤ d) (_hm : 2 ≤ m) :
    2 + 2 * m ≤ d * m + d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_mul 2 k m]
  omega
