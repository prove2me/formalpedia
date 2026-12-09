-- Prove2me | solution 1 for GromovDistanceSNFCore.bip_cactus_order_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:08:15.874676+00:00
-- url     : https://prove2.me/submissions/8d730fab-bba5-4daf-b783-e11cf8c26a97

theorem solution (K b : Nat) (hK : 2 <= K) (hb : b <= K) :
    (2 + (K - 2) + 1) + (K - b) = 1 + 2 * K - b := by
  omega
