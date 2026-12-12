-- Prove2me | solution 1 for LogRankBarrierSharp.scale3_inj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:57:06.551916+00:00
-- url     : https://prove2.me/submissions/554b6570-be0a-4182-a7c6-083210fed24d

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {N : Int} (hN : N ≠ 0) {u v : Int × Int × Int}
    (h : (N * u.1, N * u.2.1, N * u.2.2) = (N * v.1, N * v.2.1, N * v.2.2)) : u = v := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  have h1 : N * u1 = N * v1 := congrArg Prod.fst h
  have h2 : N * u2 = N * v2 := congrArg (fun p => p.2.1) h
  have h3 : N * u3 = N * v3 := congrArg (fun p => p.2.2) h
  rw [Int.eq_of_mul_eq_mul_left hN h1, Int.eq_of_mul_eq_mul_left hN h2, Int.eq_of_mul_eq_mul_left hN h3]
