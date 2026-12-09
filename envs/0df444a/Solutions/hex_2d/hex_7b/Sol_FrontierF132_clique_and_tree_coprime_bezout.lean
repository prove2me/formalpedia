-- Prove2me | solution 1 for FrontierF132.clique_and_tree_coprime_bezout
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:01:41.328503+00:00
-- url     : https://prove2.me/submissions/051609e3-5d9a-4d46-83ad-7869e58833e1

theorem solution (q : Int) :
    (1 : Int) * q + (-1) * (q - 1) = 1 ∧ (1 : Int) * 2 + (-1) * 1 = 1 := by
  constructor <;> omega
