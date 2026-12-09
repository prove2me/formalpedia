-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.multipartite_m_coprime_2m1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:54:18.423904+00:00
-- url     : https://prove2.me/submissions/aa309ad0-1b81-4c60-a85f-20f36e1a14c7

theorem solution (m : Nat) (hm : m ≥ 1) :
    Nat.gcd m (2 * m - 1) = 1 := by
  have hdiv : Nat.gcd m (2 * m - 1) ∣ 1 := by
    have hd1 : Nat.gcd m (2 * m - 1) ∣ 2 * m :=
      Nat.dvd_trans (Nat.gcd_dvd_left m (2 * m - 1)) (Nat.dvd_mul_left m 2)
    have hd2 : Nat.gcd m (2 * m - 1) ∣ (2 * m - 1) := Nat.gcd_dvd_right m (2 * m - 1)
    have heq : (2 * m - 1) + 1 = 2 * m := by omega
    rw [← heq] at hd1
    exact (Nat.dvd_add_right hd2).mp hd1
  exact Nat.eq_one_of_dvd_one hdiv
