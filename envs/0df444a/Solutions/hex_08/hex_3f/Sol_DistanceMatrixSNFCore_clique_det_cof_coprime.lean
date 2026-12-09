-- Prove2me | solution 1 for DistanceMatrixSNFCore.clique_det_cof_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:49:17.620124+00:00
-- url     : https://prove2.me/submissions/d4c0f5b9-aea5-4acc-92b2-262371782fa9

theorem solution (m : Nat) (hm : m ≥ 1) :
    Nat.gcd (m - 1) m = 1 := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hdiv : Nat.gcd k (k + 1) ∣ 1 := by
      have hd1 : Nat.gcd k (k + 1) ∣ k := Nat.gcd_dvd_left k (k + 1)
      have hd2 : Nat.gcd k (k + 1) ∣ k + 1 := Nat.gcd_dvd_right k (k + 1)
      exact (Nat.dvd_add_right hd1).mp hd2
    exact Nat.eq_one_of_dvd_one hdiv
