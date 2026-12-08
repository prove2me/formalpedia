-- Prove2me | solution 1 for LineGraphCore.triangular_odd_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:39:51.918861+00:00
-- url     : https://prove2.me/submissions/f4a63b2f-7d21-485c-bed9-781321632aef

theorem solution (k : Nat) (hk : 2 ≤ k) :
    let n := 2 * k + 1
    let M := n * (n - 1) / 2
    (n - 1) + (M - 2 * n + 2) + (n - 2) + 1 = M := by
  dsimp only
  have hM : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
    have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub, Nat.mul_comm (2 * k + 1) (2 * k), Nat.mul_assoc 2 k (2 * k + 1),
          Nat.mul_comm k (2 * k + 1)]
    rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hM]
  have hge : 2 * (2 * k + 1) ≤ (2 * k + 1) * k := by
    calc
      2 * (2 * k + 1) = (2 * k + 1) * 2 := Nat.mul_comm 2 (2 * k + 1)
      _ ≤ (2 * k + 1) * k := Nat.mul_le_mul_left (2 * k + 1) hk
  omega
