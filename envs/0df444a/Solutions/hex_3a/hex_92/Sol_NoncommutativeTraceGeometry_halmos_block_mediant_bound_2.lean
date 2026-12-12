-- Prove2me | solution 2 for NoncommutativeTraceGeometry.halmos_block_mediant_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:17:09.055302+00:00
-- url     : https://prove2.me/submissions/1b9bdaec-0e0c-483d-9e2c-aaa3fd6825e5

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (N D : Int) (blocks : List (Int × Int))
    (hblocks : ∀ b ∈ blocks, D * b.1 ≤ N * b.2) :
    D * sumPairsFirst blocks ≤ N * sumPairsSecond blocks := by
  induction blocks with
  | nil => simp [sumPairsFirst, sumPairsSecond]
  | cons hd tl ih =>
    simp only [sumPairsFirst, sumPairsSecond]
    have hhd := hblocks hd (List.mem_cons_self ..)
    have htl := ih (fun b hb => hblocks b (List.mem_cons_of_mem hd hb))
    have h1 : D * (hd.1 + sumPairsFirst tl) = D * hd.1 + D * sumPairsFirst tl := by grind
    have h2 : N * (hd.2 + sumPairsSecond tl) = N * hd.2 + N * sumPairsSecond tl := by grind
    omega
