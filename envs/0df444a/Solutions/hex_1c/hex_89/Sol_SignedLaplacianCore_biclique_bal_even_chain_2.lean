-- Prove2me | solution 2 for SignedLaplacianCore.biclique_bal_even_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:03:41.543641+00:00
-- url     : https://prove2.me/submissions/65f45283-217e-465c-9895-51f94d6c0c15

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (k : Nat) :
    (2 * k) ∣ ((2 * k) * (2 * k - 1) * (2 * k - 1)) := by
  refine ⟨(2 * k - 1) * (2 * k - 1), ?_⟩
  rw [Nat.mul_assoc]
