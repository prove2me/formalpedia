-- Prove2me | solution 1 for DistanceLaplacianCritical.multipartite_snf_chain_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:06:04.558963+00:00
-- url     : https://prove2.me/submissions/55c99bcc-0478-4a86-84ab-c57b6aa471b3

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V
import Theorems.hex_ec.hex_5f.Thm_DistanceLaplacianCritical_multipartite_g1_div_d_dvd_N

open DistanceLaplacianCritical

theorem solution (r N g1 g2 g3 : Nat)
    (_h12 : g1 ∣ g2) (h23 : g2 ∣ g3) (hdvd : g1 ∣ (1 + r) * N) :
    (g1 * g2 / Nat.gcd (1 + r) g1) ∣ (N * g3) := by
  have hd_dvd_g1 : Nat.gcd (1 + r) g1 ∣ g1 := Nat.gcd_dvd_right (1 + r) g1
  have hrewrite : g1 * g2 / Nat.gcd (1 + r) g1 = (g1 / Nat.gcd (1 + r) g1) * g2 := by
    rw [Nat.mul_comm g1 g2, Nat.mul_div_assoc g2 hd_dvd_g1, Nat.mul_comm]
  rw [hrewrite]
  have hA : (g1 / Nat.gcd (1 + r) g1) ∣ N := multipartite_g1_div_d_dvd_N r N g1 hdvd
  exact Nat.mul_dvd_mul hA h23
