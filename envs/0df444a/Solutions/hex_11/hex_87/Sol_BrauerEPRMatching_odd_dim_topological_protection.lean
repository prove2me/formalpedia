-- Prove2me | solution 1 for BrauerEPRMatching.odd_dim_topological_protection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:59:06.32793+00:00
-- url     : https://prove2.me/submissions/af06d0e9-64e3-4fd1-8d71-f381a04de0c4

theorem solution (k p q m_pos : Int)
    (hsum : 2 * p + 2 * q + m_pos = 2 * k + 1) (hm_nonneg : 0 ≤ m_pos) :
    1 ≤ m_pos := by
  omega
