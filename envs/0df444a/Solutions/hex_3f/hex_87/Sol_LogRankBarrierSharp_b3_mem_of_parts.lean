-- Prove2me | solution 1 for LogRankBarrierSharp.b3_mem_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:55:03.538022+00:00
-- url     : https://prove2.me/submissions/04ec0241-3504-4e28-9a7e-75b53b6664d3

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {p : Nat × Nat × Nat} {s : Int × Int × Int}
    (hp : p ∈ b3Perms) (hs : s ∈ b3Signs) :
    signedPermMat3 p s.1 s.2.1 s.2.2 ∈ b3Group := by
  unfold b3Group
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨s, hs, rfl⟩⟩
