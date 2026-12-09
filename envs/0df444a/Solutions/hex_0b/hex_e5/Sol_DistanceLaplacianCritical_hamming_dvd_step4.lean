-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_dvd_step4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:08:29.500179+00:00
-- url     : https://prove2.me/submissions/4e613082-e728-4857-806e-9e49cc929b49

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q : Nat) (hd : 2 ≤ d) :
    hammingT d q * (hammingM d q * q ^ (d - 2)) ∣ hammingT d q * (hammingM d q * q ^ (d - 1)) := by
  have hexp : q ^ (d - 1) = q ^ (d - 2) * q := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    rw [h1, Nat.pow_succ]
  rw [hexp]
  refine ⟨q, ?_⟩
  rw [Nat.mul_assoc (hammingT d q), Nat.mul_assoc (hammingM d q)]
