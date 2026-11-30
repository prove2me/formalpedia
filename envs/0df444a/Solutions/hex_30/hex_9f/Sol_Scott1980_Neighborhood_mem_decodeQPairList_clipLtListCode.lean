-- Prove2me | solution 1 for Scott1980.Neighborhood.mem_decodeQPairList_clipLtListCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:09:12.765192+00:00
-- url     : https://prove2.me/submissions/12242690-7fb7-4a3a-9f43-2764a3324ad3

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_f1.hex_5a.Thm_Scott1980_Neighborhood_decodeRatPair_clipLtCode
import Theorems.hex_f3.hex_38.Thm_Scott1980_Neighborhood_decodeQPairList_singletonCode
import Theorems.hex_12.hex_a4.Thm_Scott1980_Neighborhood_mem_decodeQPairList
import Theorems.hex_67.hex_b7.Thm_Scott1980_Neighborhood_mem_decodeQPairList_flatMapCode


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (m c : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (clipLtListCode m c) ↔
      ∃ p0 ∈ decodeQPairList c, p = qpClipLt (decodeRat m) p0 := by
  unfold clipLtListCode
  rw [mem_decodeQPairList_flatMapCode]
  constructor
  · rintro ⟨y, hy, hp⟩
    rw [decodeQPairList_singletonCode, List.mem_singleton, decodeRatPair_clipLtCode] at hp
    exact ⟨decodeRatPair y, (mem_decodeQPairList c (decodeRatPair y)).mpr ⟨y, hy, rfl⟩, hp⟩
  · rintro ⟨p0, hp0, hp⟩
    obtain ⟨y, hy, rfl⟩ := (mem_decodeQPairList c p0).mp hp0
    exact ⟨y, hy, by
      rw [decodeQPairList_singletonCode, List.mem_singleton, decodeRatPair_clipLtCode]; exact hp⟩
end Scott1980.Neighborhood
