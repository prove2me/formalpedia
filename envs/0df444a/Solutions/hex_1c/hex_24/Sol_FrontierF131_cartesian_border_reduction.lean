-- Prove2me | solution 1 for FrontierF131.cartesian_border_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:46:08.213978+00:00
-- url     : https://prove2.me/submissions/12bfb435-7648-41d2-9280-71f52708ec22

theorem solution (a0 ai b0 : Int) :
    (a0 + b0) + (ai - a0) = ai + b0 := by
  omega
